{-# OPTIONS --safe --cubical-compatible #-}

open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Reference (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Circuit.Delorme.Language A neg half π
open import Data.Product using (Σ ; _×_ ; _,_ ; ∃ ; ∃₂ ; proj₁ ; proj₂)

open import Data.Nat.Base using (ℕ ; suc)
import Circuit.Delorme.Circuit A neg half π S as Code
open Code using (module C ; module Q ; compile ; cx ; guardZ ; short)
open import Circuit.Delorme.Step A neg half π
open import Circuit.Delorme.Expand A neg half π using (expand)
import Circuit.Delorme.Bridge A neg half π as Bridge
import Circuit.Delorme.Coefficients A neg half π S as Coeff

-- Rotation-based spelling (§3.1.2), with the new control first.
-- CZ is drawn as H on the target, stretched CX, H on the target.
-- This fixes an orientation for the symmetric CZ shorthand.
import Circuit.Delorme.Derivation A neg half π S as Derivation
import Circuit.Delorme.Target A neg half π S as Target
open Target using (last ; cz)
open Code using (End ; pad)
open C using (_▷_ ; _⊗_ ; id)
open import Data.Nat.Properties using (+-comm)
open import Data.Nat.Base using (_+_)
import Relation.Binary.PropositionalEquality as Eq
import Circuit.Typed.Words

module Successor (n : ℕ) (lower : W → End (suc n)) where
  up : W → End (suc (suc n))
  up w = id {1} ⊗ lower w

  control-phase : Angle → End (suc (suc n))
  control-phase t = pad n (lower (Z t))

  rotation : Angle → End (suc (suc n))
  rotation a = up (R (half a)) ▷ cz n ▷ up (R (neg (half a))) ▷ cz n

  gate : Gate → End (suc (suc n))
  gate (phase a) = control-phase a
  gate (rx a) = rotation a
  gate (x a) = control-phase (half a) ▷ rotation a
  gate (z a) = control-phase (half a) ▷ last (suc n) ▷ rotation a ▷ last (suc n)

  module Words = Circuit.Typed.Words.Interpret Q.Gate gate

controlled : ∀ n → W → End (suc n)
controlled 0 = short
controlled (suc n) = Successor.Words.read n (controlled n)

module Presentation (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle) where
  module A₀ = Derivation.Basis Euler
  module B = A₀.B

  -- These additional local equations let us change between the two
  -- expansions syntactically. They are checked separately on matrices.
  data Rules : C.Rule where
    core : ∀ {i j} {f g : C.Circuit i j} → A₀.Rules f g → Rules f g
    hh : ∀ n → Rules (last n ▷ last n) id
    swap : ∀ n a → Rules (last n ▷ compile n (X a) ▷ last n) (compile n (Z a))
    fix : ∀ n a → Rules (last n ▷ compile n (P a) ▷ last n) (compile n (P a))
    echo : ∀ n t →
      Rules (cz n ▷ id {1} ⊗ compile n (X t) ▷ cz n)
            (compile (suc n) (Z π) ▷ id {1} ⊗ compile n (X t) ▷ compile (suc n) (Z π))

  module In (Laws : C.Rule) where
    module T = C.Theory Laws
    open T

    Admits : Set
    Admits = ∀ {i j} {f g : C.Circuit i j} → Rules f g → f ≈ g

    module Around {m : ℕ} (f : End m) (ff : f ▷ f ≈ id) where
      wrap : End m → End m
      wrap g = f ▷ g ▷ f

      exchange : ∀ {g h} → g ≈ h → wrap g ≈ wrap h
      exchange e = seq refl (seq e refl)

      remove : ∀ (g : End m) → f ▷ f ▷ g ≈ g
      remove g = trans (sym assoc) (trans (seq ff refl) left-unit)

      twice : ∀ g → wrap (wrap g) ≈ g
      twice g = trans (seq refl assoc) (trans (remove _)
                  (trans assoc (trans (seq refl ff) right-unit)))

      pair : ∀ {a b c d} → wrap a ≈ c → wrap b ≈ d → wrap (a ▷ b) ≈ c ▷ d
      pair {a} {b} p q = trans (sym product) (seq p q)
        where
        product : wrap a ▷ wrap b ≈ wrap (a ▷ b)
        product = trans assoc (seq refl (trans assoc
                    (trans (seq refl (remove _)) (sym assoc))))

    module Width (coeff : Q.Coefficients)
                 (data₀ : Coeff.For.Data coeff Euler)
                 (half-neg : ∀ a → half (neg a) ≈θ neg (half a))
                 where
      module K = Coeff.For coeff Euler
      module Build = K.Build data₀
      module Old = A₀.Target Laws

      private
        pad-cong : ∀ {i j} (e : i + 1 Eq.≡ j) {f g : End i} → f ≈ g →
          Eq.subst End e (f ⊗ id {1}) ≈ Eq.subst End e (g ⊗ id {1})
        pad-cong Eq.refl p = par p refl

        pad-erase : ∀ {i j} (e : i + 1 Eq.≡ j) {f g : End i} → f ▷ g ≈ id →
          Eq.subst End e (f ⊗ id {1}) ▷ Eq.subst End e (g ⊗ id {1}) ≈ id
        pad-erase Eq.refl p = trans (sym interchange) (trans (par p left-unit) tensor-id)

      -- Only the preceding width enters the Z expansion. In particular
      -- this proof cannot use the sign equation it will help to derive.
      module At (n : ℕ)
                (lower : ∀ {u v} → u B.≈ v → compile n u ≈ compile n v)
                (hh′ : last (suc n) ▷ last (suc n) ≈ id)
                (cx² : cx n ▷ cx n ≈ id)
                (fix′ : ∀ a → last n ▷ compile n (P a) ▷ last n ≈ compile n (P a))
                (scalar′ : ∀ a → cx n ▷ id {1} ⊗ compile n (P a) ▷ cx n ≈ id {1} ⊗ compile n (P a))
                (swap′ : ∀ a → last n ▷ compile n (X a) ▷ last n ≈ compile n (Z a)) where
        module U₀ = Successor n (compile n)
        module Raw = Successor n (controlled n)
        module H = Around (last (suc n)) hh′
        module N = Around (cx n) cx²
        open U₀ using (up)

        lift-derivation : ∀ {a b} → a B.≈ b → up a ≈ up b
        lift-derivation p = par refl (lower p)

        merge : ∀ a b → up a ▷ up b ≈ up (a • b)
        merge a b = trans (sym interchange) (par left-unit (sym (Old.equal (Code.seq n a b))))

        h-up : ∀ a b → last n ▷ compile n a ▷ last n ≈ compile n b → H.wrap (up a) ≈ up b
        h-up a b e = trans (seq refl (sym interchange))
          (trans (sym interchange) (par (trans (seq refl left-unit) left-unit) e))

        -- Two identical involutions on the two sides of the CX.
        cz² : cz n ▷ cz n ≈ id
        cz² = trans (sym (H.pair refl refl))
          (trans (H.exchange cx²) (trans (seq refl left-unit)
            hh′))

        module Echo = Around (cz n) cz²

        conjugate : ∀ f → H.wrap (Echo.wrap f) ≈ N.wrap (H.wrap f)
        conjugate f = H.pair (H.twice (cx n)) (H.pair refl (H.twice (cx n)))

        fix-scalar : ∀ t → Echo.wrap (up (P t)) ≈ up (P t)
        fix-scalar t =
          let fixed = h-up (P t) (P t) (fix′ t) in
          trans (sym (H.twice _)) (trans (H.exchange (trans (conjugate _)
            (trans (N.exchange fixed) (scalar′ t)))) fixed)

        -- Scalar contributions of the two opposite Rx half-angles cancel.
        cancel-phases : ∀ t → up (P (neg (half t))) ▷ up (P (neg (half (neg t)))) ≈ id
        cancel-phases t = trans (merge _ _)
          (trans (lift-derivation proof) (trans (par refl (Old.equal (Code.unit n))) tensor-id))
          where
          module MA = Monoid A
          s = half t
          u = half (neg t)
          inverse = K.Data.inverse data₀
          sum-zero = MA.trans (MA.∙-cong (MA.sym (half-neg t)) MA.refl) (inverse u)
          proof = B.trans (B.axiom (B.p+ (neg s) (neg u)))
                    (B.trans (B.axiom (B.pθ sum-zero)) (B.axiom B.p₀))

        split-r : ∀ t → up (R t) ≈ up (P (neg (half t))) ▷ up (X t)
        split-r t = trans (lift-derivation (B.axiom (B.expand t))) (sym (merge _ _))

        strip : ∀ a → U₀.rotation a ≈ up (X (half a)) ▷ Echo.wrap (up (X (neg (half a))))
        strip a = trans (seq left right)
          (trans assoc (seq refl (trans (sym assoc) (trans (seq (cancel-phases t) refl) left-unit))))
          where
          t = half a
          left : up (R t) ≈ up (X t) ▷ up (P (neg (half t)))
          left = trans (lift-derivation (B.trans (B.axiom (B.expand t))
                  (B.sym (B.axiom (B.central (x t) _))))) (sym (merge _ _))
          right : Echo.wrap (up (R (neg t))) ≈ up (P (neg (half (neg t)))) ▷ Echo.wrap (up (X (neg t)))
          right = trans (Echo.exchange (split-r (neg t))) (Echo.pair (fix-scalar _) refl)

        z-form : ∀ a → H.wrap (U₀.rotation a) ≈ up (Z (half a)) ▷ N.wrap (up (Z (neg (half a))))
        z-form a = trans (H.exchange (strip a))
          (H.pair (h-up _ _ (swap′ (half a)))
            (trans (conjugate _) (N.exchange (h-up _ _ (swap′ (neg (half a)))))))

        EchoLaw : Set
        EchoLaw = ∀ a → Echo.wrap (up (X a)) ≈
          compile (suc n) (Z π) ▷ up (X a) ▷ compile (suc n) (Z π)

        x-form : EchoLaw → ∀ a → U₀.rotation a ≈
          up (X (half a)) ▷ compile (suc n) (Z π) ▷ up (X (neg (half a))) ▷ compile (suc n) (Z π)
        x-form e a = trans (strip a) (seq refl (e (neg (half a))))

        -- Changing basis at the next width follows from the same
        -- rotation expansion. The guard phase is fixed by target H.
        swap-next : EchoLaw → (∀ a → H.wrap (guardZ n a) ≈ guardZ n a) →
                    ∀ a → H.wrap (compile (suc n) (X a)) ≈ compile (suc n) (Z a)
        swap-next e fixed a = H.pair (fixed (half a))
          (trans (H.exchange (sym (x-form e a))) (z-form a))

        erase-guard : ∀ t → guardZ n (neg t) ▷ guardZ n t ≈ id
        erase-guard t = pad-erase (+-comm (suc n) 1) (trans (sym (Old.equal
          (Code.seq n (Z (neg t)) (Z t)))) (trans (lower cancel) (Old.equal (Code.unit n))))
          where
          inv = Monoid.trans A (Build.comm (neg t) t) (K.Data.inverse data₀ t)
          cancel = B.trans (B.axiom (B.z+ (neg t) t))
            (B.trans (B.axiom (B.zθ inv)) (B.axiom B.z₀))

        module Replace (ih : ∀ w → controlled n w ≈ compile n w) where
          guard-ok : ∀ a → Raw.control-phase a ≈ guardZ n a
          guard-ok a = pad-cong (+-comm (suc n) 1) (ih (Z a))

          rotation-ok : ∀ a → Raw.rotation a ≈ U₀.rotation a
          rotation-ok a = seq (par refl (ih _)) (seq refl (seq (par refl (ih _)) refl))

          z-ok : ∀ a → controlled (suc n) (Z a) ≈ compile (suc n) (Z a)
          z-ok a = seq (guard-ok (half a)) (trans (H.exchange (rotation-ok a)) (z-form a))

          gate-ok : EchoLaw → ∀ g → Raw.gate g ≈ compile (suc n) [ g ]ʷ
          gate-ok e (phase a) = guard-ok a
          gate-ok e (z a) = z-ok a
          gate-ok e (x a) = seq (guard-ok (half a)) (trans (rotation-ok a) (x-form e a))
          gate-ok e (rx a) = trans (rotation-ok a)
            (trans (x-form e a)
            (sym (trans (sym assoc) (trans (seq (erase-guard (half a)) refl) left-unit))))

          word-ok : EchoLaw → ∀ w → controlled (suc n) w ≈ compile (suc n) w
          word-ok e ε = refl
          word-ok e [ g ]ʷ = gate-ok e g
          word-ok e (u • v) = seq (word-ok e u) (word-ok e v)

    module Proof (coeff : Q.Coefficients)
                 (data₀ : Coeff.For.Data coeff Euler)
                 (half-neg : ∀ a → half (neg a) ≈θ neg (half a))
                 (prior : Admits) where
      module Derive = A₀.Target.Derive Laws coeff data₀ (λ p → prior (core p))
      module At (n : ℕ) = Width.At coeff data₀ half-neg n (Derive.induction n)
        (prior (hh (suc n))) (prior (core (A₀.twice n))) (λ a → prior (fix n a))
        (λ a → prior (core (A₀.scalar n a))) (λ a → prior (swap n a))

      bridge : ∀ n w → controlled n w ≈ compile n w
      bridge 0 w = refl
      bridge (suc n) = At.Replace.word-ok n (bridge n) (λ a → prior (echo n a))
