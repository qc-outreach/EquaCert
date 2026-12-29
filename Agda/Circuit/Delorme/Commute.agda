{-# OPTIONS --safe --cubical-compatible #-}

-- Extend the parity/diagonal commutation from n to n+1 controls.
-- The only certified derivations used are at n controls.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Commute (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Nat.Base using (ℕ ; suc)
open import Data.Product.Base using (_×_)
open import Circuit.Delorme.Language A neg half π using (Angle ; Z ; _•_ ; _+θ_ ; _≈θ_)
open import Circuit.Delorme.Step A neg half π using (U ; V ; G)
open import Circuit.Delorme.Thesis A neg half π S using (module Theory ; CX)
import Circuit.Delorme.Circuit A neg half π S as Code
open Code using (module C ; End ; compile ; cx ; guardZ)
open C using (id ; _⊗_ ; _▷_)
import Circuit.Delorme.Distance A neg half π S as Distance
import Circuit.Delorme.Guard A neg half π S as Guard
import Circuit.Delorme.Scalar A neg half π S as Scalar
import Circuit.Delorme.Local A neg half π S as Local
import Circuit.Delorme.Stage A neg half π S as Stage
import Circuit.Delorme.Derivation A neg half π S as Derivation

module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle)
            (link : Distance.With.Bridge Euler) where
  open Theory Euler using (module T ; module Prior ; nested ; lift² ; swap²)
  open T using (_≈_ ; refl ; seq ; par ; trans ; sym ; assoc ; left-unit ;
                right-unit ; interchange ; tensor-id)
  open Local.With Euler using (cx²)
  open Derivation.At using (read)
  open Scalar.With Euler link using (middle)
  open Guard.With Euler link using (_∥_ ; change ; product ; lift ; up ; push₃ ;
                                    pad-cong ; pad-pair ; cx-guard ; top)
  module D = Distance.With Euler
  module Route = D.Proof link cx²
  module St = Stage.With Euler
  module B = St.B

  Plain Parity : ℕ → Set
  Plain n = ∀ a b → read n (U b • G a) ≈ read n (G a • U b)
  Parity n = ∀ a b → read n (V (Z a) • U (Z b)) ≈ read n (U (Z b) • V (Z a))

  module Generic where
    module Conj {i : ℕ} (f : End i) (ff : f ▷ f ≈ id) where
      open Prior.Around f ff public

      preserve : ∀ {g h} → g ∥ h → wrap g ∥ wrap h
      preserve e = trans (sym (pair refl refl)) (trans (exchange e) (pair refl refl))

      reflect : ∀ {g h} → wrap g ∥ wrap h → g ∥ h
      reflect {g} {h} e = change (sym (twice g)) (sym (twice h)) (preserve e)

      fixed : ∀ {g} → g ∥ f → wrap g ≈ g
      fixed e = trans (seq refl e) (remove _)

      square : ∀ {g} → g ▷ g ≈ id → wrap g ▷ wrap g ≈ id
      square gg = trans (sym (pair refl refl))
        (trans (exchange gg) (trans (seq refl left-unit) ff))

    nest : ∀ {i} (a b f : End i) →
           a ▷ (b ▷ f ▷ b) ▷ a ≈ (a ▷ b) ▷ f ▷ b ▷ a
    nest a b f = trans (seq refl assoc) (trans (seq refl (seq refl assoc)) (sym assoc))

    -- Multiply commutations on both sides, respecting time order.
    left : ∀ {i} {f g h : End i} → f ∥ h → g ∥ h → (f ▷ g) ∥ h
    left p q = sym (product (sym p) (sym q))

    cx-square : ∀ n → cx n ▷ cx n ≈ id
    cx-square 0 = cx²
    cx-square (suc n) = Route.distant n

  open Generic public

  module At (n : ℕ) where
    -- A' and B' are the CXs from the first and second control to the
    -- final target. X' and the swap act only on those two controls.
    A' B' X' : End (suc (suc (suc n)))
    A' = cx (suc n)
    B' = up (cx n)
    X' = CX ⊗ id {suc n}

    B² = lift² (cx-square n)
    X² : X' ▷ X' ≈ id
    X² = trans (sym interchange) (trans (par cx² left-unit) tensor-id)

    module F = Conj A' (Route.distant n)
    module N = Conj B' B²
    module First = Conj X' X²
    module Swap = Conj (top n) (swap² n)

    -- The triangle gives A' B' = X' B' X'. The latter is involutive,
    -- so the two CXs with a common target commute.
    triangle : A' ▷ B' ≈ First.wrap B'
    triangle = trans (seq (Route.triangle n) refl)
      (trans assoc (seq refl (trans assoc (seq refl (trans assoc
        (trans (seq refl B²) right-unit))))))

    common-target : A' ∥ B'
    common-target = trans (sym left-unit)
      (trans (seq (sym (nested B² (Route.distant n))) refl)
       (trans assoc (trans (seq refl square) right-unit)))
      where
      square : (A' ▷ B') ▷ (A' ▷ B') ≈ id
      square = trans (seq triangle triangle) (First.square B²)

    -- Reorder the two conjugations, or replace both CXs using the
    -- triangle. The same suffix is untouched by X' and by the swap.
    exchange : ∀ f → F.wrap (N.wrap f) ≈ N.wrap (F.wrap f)
    exchange f = trans (nest A' B' f)
      (trans (seq common-target (seq refl (sym common-target))) (sym (nest B' A' f)))

    common : ∀ (f : End (suc n)) →
      F.wrap (N.wrap (up (up f))) ≈ First.wrap (N.wrap (up (up f)))
    common f = trans (nest A' B' (up (up f)))
      (trans (seq triangle (seq refl (trans (sym common-target) triangle)))
        (sym (First.pair refl (First.pair (First.fixed (D.disjoint CX f)) refl))))

    module Proof (comm : ∀ a b → (a +θ b) ≈θ (b +θ a))
                 (cert : St.Certified n) (plain : Plain n) (previous : Parity n) where
      g u v : Angle → End (suc (suc (suc n)))
      g a = up (guardZ n a)
      u a = up (up (compile n (Z a)))
      v a = N.wrap (u a)

      module Facts where
        z : ∀ a b → compile n (Z a) ∥ compile n (Z b)
        z a b = trans (sym (St.D.equal (Code.seq n (Z a) (Z b))))
          (trans (St.Certified.derive cert word) (St.D.equal (Code.seq n (Z b) (Z a))))
          where
          word = B.trans (B.axiom (B.z+ a b))
            (B.trans (B.axiom (B.zθ (comm a b))) (B.sym (B.axiom (B.z+ b a))))

        gg : ∀ a b → g a ∥ g b
        gg a b = lift (trans (sym (pad-pair n _ _))
                     (trans (pad-cong n (z a b)) (pad-pair n _ _)))

        gu : ∀ a b → g a ∥ u b
        gu a b = lift (sym (plain a (Z b)))

        gv : ∀ a b → g a ∥ v b
        gv a b = product move (product (gu a b) move)
          where move = lift (sym (cx-guard n a))

        vu : ∀ a b → v a ∥ u b
        vu a b = change push₃ refl (lift (previous a b))

        expand : ∀ a → read (suc n) (U (Z a)) ≈ g (half a) ▷ u (half a) ▷ v (neg (half a))
        expand a = trans (sym push₃) (seq refl (seq refl (sym push₃)))

        fg : ∀ a → F.wrap (g a) ≈ g a
        fg a = F.fixed (sym (middle n (compile n (Z a))))

        -- Conjugate the previous commutation by the swap to change
        -- the control from the second wire to the first.
        fu-u : ∀ a b → F.wrap (u a) ∥ u b
        fu-u a b = change (sym moved) (sym (Swap.fixed (D.disjoint _ _)))
                          (Swap.preserve (vu a b))
          where
          moved : Swap.wrap (v a) ≈ F.wrap (u a)
          moved = Swap.pair (sym (Route.by-control n))
                    (Swap.pair (Swap.fixed (D.disjoint _ _)) (sym (Route.by-control n)))

        -- For a doubly conjugated word use the triangle instead.
        fv-u : ∀ a b → F.wrap (v a) ∥ u b
        fv-u a b = change (common (compile n (Z a)))
                   (sym (First.fixed (D.disjoint CX _))) (First.preserve (vu a b))

        -- Conjugating both sides by B' reduces these to the two
        -- previous cases, because B' commutes with A'.
        fu-v : ∀ a b → F.wrap (u a) ∥ v b
        fu-v a b = N.reflect (change (sym (exchange (u a))) (N.twice (u b)) (fv-u a b))

        fv-v : ∀ a b → F.wrap (v a) ∥ v b
        fv-v a b = N.reflect (change
          (trans (sym (exchange (v a))) (F.exchange (N.twice (u a))))
          (N.twice (u b)) (fu-u a b))

        -- Each of the three left factors commutes with every right
        -- factor. No commutation of arbitrary controlled words is used.
        factors : ∀ a b c d →
          (g a ▷ F.wrap (u a) ▷ F.wrap (v b)) ∥ (g c ▷ u c ▷ v d)
        factors a b c d =
          left (product (gg a c) (product (gu a c) (gv a d)))
            (left (product (change refl (sym (fg c)) (F.preserve (sym (gu c a))))
                           (product (fu-u a c) (fu-v a d)))
                  (product (change refl (sym (fg c)) (F.preserve (sym (gv c b))))
                           (product (fv-u b c) (fv-v b d))))

      open Facts public

      result : Parity (suc n)
      result a b = change
        (trans (F.exchange (expand a)) (F.pair (fg (half a)) (F.pair refl refl)))
        (expand b) (factors (half a) (neg (half a)) (half b) (neg (half b)))

  step : (∀ a b → (a +θ b) ≈θ (b +θ a)) →
         ∀ n → St.Certified n → Plain n → Parity n → Parity (suc n)
  step comm n = At.Proof.result n comm
