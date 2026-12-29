{-# OPTIONS --safe --cubical-compatible #-}

open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Local (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Circuit.Delorme.Language A neg half π
open import Data.Product using (_×_)
open import Data.Nat.Base using (ℕ ; suc ; _+_)
open import Data.Nat.Properties using (+-comm ; ≡-irrelevant)
import Relation.Binary.PropositionalEquality as Eq
import Circuit.Delorme.Circuit A neg half π S as Code
open Code using (module C ; module Q ; End ; compile ; cx ; short)
open C using (box ; id ; _▷_ ; _⊗_)
open import Circuit.Delorme.Thesis A neg half π S
open import Circuit.Delorme.Target A neg half π S using (last ; cz)
open import Circuit.Delorme.Step A neg half π using (U ; V ; G)
import Circuit.Delorme.Coefficients A neg half π S as Coeff
import Circuit.Delorme.Derivation A neg half π S as Derivation
import Circuit.Delorme.Reference A neg half π S as Reference

module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle) where
  open Theory Euler hiding (cz)
  open T using (_≈_ ; refl ; seq ; par ; trans ; sym ; axiom)
  open Derivation.At using (read)
  module Pr = Reference.Presentation Euler
  module B = Pr.B
  module Base = Pr.A₀
  module Had = Prior.Around H (axiom (ax hh))

  -- Literal gate labels need not be definitionally equal when they
  -- agree modulo a period. No such conversion is assumed for Rx.
  record Requirements : Set where
    field
      p-label : ∀ {a b} → a ≈θ b → short (P a) ≈ short (P b)
      z-label : ∀ {a b} → a ≈θ b → short (Z a) ≈ short (Z b)
      z-add : ∀ a b → short (Z a) ▷ short (Z b) ≈ short (Z (a +θ b))

      -- Remaining multi-wire equations. Here n+1 excludes the plain
      -- case already derived below.
      distant : ∀ n → cx (suc n) ▷ cx (suc n) ≈ id
      plain-pass : ∀ n a b → read (suc n) (U b • G a) ≈ read (suc n) (G a • U b)
      parity-pass : ∀ n a b → read (suc n) (V b • G a) ≈ read (suc n) (G a • V b)
      scalar : ∀ n a → read (suc n) (V (P a)) ≈ read (suc n) (U (P a))
      axis : ∀ n a → read n (V (X a)) ≈ read n (U (X a))
      commuteZ : ∀ n a b → read n (V (Z a) • U (Z b)) ≈ read n (U (Z b) • V (Z a))
      sign : ∀ n → read n (G π • V (Z π)) ≈ read n (U (Z π))
      swap : ∀ n a → last (suc n) ▷ compile (suc n) (X a) ▷ last (suc n) ≈ compile (suc n) (Z a)
      echo : ∀ n t →
        cz n ▷ id {1} ⊗ compile n (X t) ▷ cz n ≈
        compile (suc n) (Z π) ▷ id {1} ⊗ compile n (X t) ▷ compile (suc n) (Z π)

  -- Scalars slide through arbitrary endomorphisms by interchange.
  central : ∀ {n} (f : End n) a →
            f ▷ box (Q.scalar a) ⊗ id {n} ≈ box (Q.scalar a) ⊗ id {n} ▷ f
  central f a = trans (seq (sym unitor) refl)
                 (trans (sym (T.commute (box (Q.scalar a)) f)) (seq refl unitor))
    where unitor = axiom (wire (left f))

  module Single (period : τ ≈θ zeroθ)
                (p-label : ∀ {a b} → a ≈θ b → short (P a) ≈ short (P b))
                (z-label : ∀ {a b} → a ≈θ b → short (Z a) ≈ short (Z b))
                (z-add : ∀ a b → short (Z a) ▷ short (Z b) ≈ short (Z (a +θ b))) where
    z-zero : short (Z zeroθ) ≈ id
    z-zero = trans (sym (z-label period)) (axiom (ax z-period))

    valid : ∀ {u v} → B.Laws u v → short u ≈ short v
    valid B.p₀ = trans (sym (p-label period))
      (trans (par (axiom (ax p)) refl) T.tensor-id)
    valid B.z₀ = z-zero
    valid B.x₀ = trans (Had.exchange z-zero)
      (trans (seq refl T.left-unit) (axiom (ax hh)))
    valid (B.p+ a b) = trans (sym T.interchange) (par (axiom (ax (p+ a b))) T.left-unit)
    valid (B.z+ a b) = z-add a b
    valid (B.x+ a b) = trans (sym (Had.pair refl refl)) (Had.exchange (z-add a b))
    valid (B.pθ eq) = p-label eq
    valid (B.zθ eq) = z-label eq
    valid (B.xθ eq) = Had.exchange (z-label eq)
    valid (B.central g a) = central (Code.atom g) a
    valid (B.expand a) = refl
    valid (B.euler a b c eq) = axiom (ax (e a b c eq))

  module One (period : τ ≈θ zeroθ) (hyp : Requirements) =
    Single period (Requirements.p-label hyp) (Requirements.z-label hyp) (Requirements.z-add hyp)

  hh-all : ∀ n → last n ▷ last n ≈ id
  hh-all 0 = axiom (ax hh)
  hh-all (suc n) = lift² (hh-all n)

  -- The phase on the control at 2π is identity, so CX cancels.
  cx² : CX ▷ CX ≈ id
  cx² = trans (seq refl (trans (sym T.left-unit) (seq (sym clean) refl)))
          (trans (axiom (ax (cx-phase τ))) clean)
    where
    clean : box (Q.P τ) ⊗ id {1} ≈ id
    clean = trans (par (axiom (ax z-period)) refl) T.tensor-id

  private
    -- Transporting a commutation through a change of width.
    cast-commute : ∀ {i j} (q : i Eq.≡ j) {f g : End i} → f ▷ g ≈ g ▷ f →
      Eq.subst End q f ▷ Eq.subst End q g ≈ Eq.subst End q g ▷ Eq.subst End q f
    cast-commute Eq.refl proof = proof

    -- The recursively placed H is the same as n idle wires followed by H.
    last-as-block : ∀ n → last n ≈ Eq.subst End (+-comm n 1) (id {n} ⊗ H)
    last-as-block 0 = sym (axiom (wire (left H)))
    last-as-block (suc n) = trans (par refl (last-as-block n))
      (trans (pad-left (+-comm n 1) (id {n} ⊗ H))
             (merge (+-comm (suc n) 1) (≡-irrelevant (Eq.cong suc (+-comm n 1)) _)))
      where
      pad-left : ∀ {i j} (q : i Eq.≡ j) (f : End i) →
        id {1} ⊗ Eq.subst End q f ≈ Eq.subst End (Eq.cong suc q) (id {1} ⊗ f)
      pad-left Eq.refl f = refl
      merge : ∀ (q : suc (n + 1) Eq.≡ suc (suc n)) →
        Eq.cong suc (+-comm n 1) Eq.≡ q →
        Eq.subst End (Eq.cong suc (+-comm n 1)) (id {1} ⊗ id {n} ⊗ H)
        ≈ Eq.subst End q (id {suc n} ⊗ H)
      merge ._ Eq.refl = cast (Eq.cong suc (+-comm n 1))
        (trans (sym (axiom (wire (regroup (id {1}) (id {n}) H)))) (par T.tensor-id refl))
        where
        cast : ∀ {i j} (q : i Eq.≡ j) {f g : End i} → f ≈ g → Eq.subst End q f ≈ Eq.subst End q g
        cast Eq.refl proof = proof

    pass-phase : ∀ n a → last n ▷ compile n (P a) ≈ compile n (P a) ▷ last n
    pass-phase 0 a = central H a
    pass-phase (suc n) a =
      trans (seq (last-as-block (suc n)) refl)
      (trans (cast-commute (+-comm (suc n) 1) (sym (T.commute (compile n (Z a)) H)))
             (seq refl (sym (last-as-block (suc n)))))

  fix-all : ∀ n a → last n ▷ compile n (P a) ▷ last n ≈ compile n (P a)
  fix-all n a = trans (sym T.assoc) (trans (seq (pass-phase n a) refl)
    (trans T.assoc (trans (seq refl (hh-all n)) T.right-unit)))

  -- The two-wire cases need only interchange, scalar naturality and
  -- the CX-phase rule. No induction hypothesis at larger widths is used.
  plain₀ : ∀ a b → read 0 (U b • G a) ≈ read 0 (G a • U b)
  plain₀ a b = sym (T.commute (short (Z a)) (short b))
  cx-pass : ∀ a → CX ▷ read 0 (G a) ≈ read 0 (G a) ▷ CX
  cx-pass a = trans (sym T.right-unit) (trans (seq refl (sym cx²))
    (trans T.assoc (trans (seq refl (sym T.assoc))
      (trans (sym T.assoc) (seq (axiom (ax (cx-phase a))) refl)))))
  product : ∀ {f g h : End 2} → f ▷ h ≈ h ▷ f → g ▷ h ≈ h ▷ g →
            (f ▷ g) ▷ h ≈ h ▷ f ▷ g
  product x₀ y₀ = trans T.assoc (trans (seq refl y₀)
    (trans (sym T.assoc) (trans (seq x₀ refl) T.assoc)))
  parity₀ : ∀ a b → read 0 (V b • G a) ≈ read 0 (G a • V b)
  parity₀ a b = product (cx-pass a) (product (plain₀ a b) (cx-pass a))
  scalar₀ : ∀ a → read 0 (V (P a)) ≈ read 0 (U (P a))
  scalar₀ a = trans (seq refl (seq widen refl))
    (trans (sym T.assoc) (trans (seq (central CX a) refl)
      (trans T.assoc (trans (seq refl cx²) (trans T.right-unit (sym widen))))))
    where
    s = box (Q.scalar a)
    across : id {1} ⊗ s ≈ s ⊗ id {1}
    across = trans (sym T.left-unit)
      (trans (sym (axiom (wire (natural s)))) T.right-unit)
    widen : read 0 (U (P a)) ≈ s ⊗ id {2}
    widen = trans (sym (axiom (wire (regroup (id {1}) s (id {1})))))
      (trans (par across refl)
      (trans (axiom (wire (regroup s (id {1}) (id {1})))) (par refl T.tensor-id)))
  admit : τ ≈θ zeroθ → Requirements → Prior.Admits
  admit period hyp (Pr.core (Base.one law)) = One.valid period hyp law
  admit _ _ (Pr.core (Base.twice 0)) = cx²
  admit _ hyp (Pr.core (Base.twice (suc n))) = Requirements.distant hyp n
  admit _ _ (Pr.core (Base.plain-pass 0 a b)) = plain₀ a b
  admit _ hyp (Pr.core (Base.plain-pass (suc n) a b)) = Requirements.plain-pass hyp n a b
  admit _ _ (Pr.core (Base.parity-pass 0 a b)) = parity₀ a b
  admit _ hyp (Pr.core (Base.parity-pass (suc n) a b)) = Requirements.parity-pass hyp n a b
  admit _ _ (Pr.core (Base.scalar 0 a)) = scalar₀ a
  admit _ hyp (Pr.core (Base.scalar (suc n) a)) = Requirements.scalar hyp n a
  admit _ hyp (Pr.core (Base.axis n a)) = Requirements.axis hyp n a
  admit _ hyp (Pr.core (Base.commuteZ n a b)) = Requirements.commuteZ hyp n a b
  admit _ hyp (Pr.core (Base.sign n)) = Requirements.sign hyp n
  admit _ _ (Pr.hh n) = hh-all n
  admit _ _ (Pr.swap 0 a) = Had.twice (short (Z a))
  admit _ hyp (Pr.swap (suc n) a) = Requirements.swap hyp n a
  admit _ _ (Pr.fix n a) = fix-all n a
  admit _ hyp (Pr.echo n t) = Requirements.echo hyp n t

  -- Full.With supplies both records for this relative entry point.
  module RelativeQC (coeff : Q.Coefficients)
                    (data₀ : Coeff.For.Data coeff Euler)
                    (half-neg : ∀ a → half (neg a) ≈θ neg (half a)) where
    module J = Q.Semantics.I coeff

    theorem3-33 : Requirements → PlacementLemmas →
                  ∀ n u v → λⁿ n u J.≃ λⁿ n v → λⁿ n u ≈ λⁿ n v
    theorem3-33 prior = Relative.theorem3-33 coeff data₀ half-neg
      (admit (Coeff.For.Data.period data₀) prior)
