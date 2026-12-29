{-# OPTIONS --safe --cubical-compatible #-}

-- Delorme, Wielding Quantum Circuits, §3.2.1, pp. 68–69.
-- Derive the local phase equations from Aᵤ. Only the arithmetic of raw
-- labels and the canonical choice of Euler coordinates are parameters.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Angles (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Circuit.Delorme.Language A neg half π
open import Data.Nat.Base using (ℕ ; suc)
open import Data.Product.Base using (_×_ ; _,_ ; ∃₂)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_)
import Circuit.Delorme.Circuit A neg half π S as Code
open Code using (module C ; module Q ; End ; short)
open C using (box ; id ; _▷_)
open import Circuit.Delorme.Thesis A neg half π S using (module Theory ; H ; τ)

-- Add full turns to a raw label, without taking a representative
-- modulo τ. In particular no equality is transported through half.
turns : ℕ → Angle → Angle
turns 0 a = a
turns (suc n) a = turns n a +θ τ

module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle) where
  open Theory Euler
  open T using (_≈_ ; refl ; seq ; par ; trans ; sym ; axiom)
  module Had = Prior.Around H (axiom (ax hh))

  record Arithmetic : Set where
    field
      -- For real angles this witnesses a − b ∈ τℤ by moving the
      -- negative multiple to the other side of a raw equality.
      representatives : ∀ {a b} → a ≈θ b → ∃₂ λ n m → turns n a ≡ turns m b

      -- Only this pair of Euler decompositions needs identical raw
      -- coordinates, including when the middle angle is a pole.
      canonical : ∀ a b → Euler a τ b ≡ Euler (a +θ b) τ τ

  module Proof (period : τ ≈θ zeroθ) (data₀ : Arithmetic) where
    open Arithmetic data₀

    private
      -- Use the same literal right-hand side of (e) twice. This
      -- comparison does not call either Z fusion or phase renaming.
      common : ∀ a b c d → Euler a τ b ≡ Euler c τ d →
        short (X a • Z τ • X b) ≈ short (X c • Z τ • X d)
      common a b c d eq with Euler a τ b in coords
      ... | s , i , j , k = trans (axiom (ax (e a τ b coords)))
          (sym (axiom (ax (e c τ d (Eq.sym eq)))))

      erase : ∀ a b → short (X a • Z τ • X b) ≈ short (X a • X b)
      erase a b = seq refl (trans (seq (axiom (ax z-period)) refl) T.left-unit)

      x-period : short (X τ) ≈ id
      x-period = trans (Had.exchange (axiom (ax z-period)))
                       (trans (seq refl T.left-unit) (axiom (ax hh)))

    x-add : ∀ a b → short (X a) ▷ short (X b) ≈ short (X (a +θ b))
    x-add a b = trans (sym (erase a b)) (trans (common a b s τ same)
      (trans (erase s τ) (trans (seq refl x-period) T.right-unit)))
      where
      s = a +θ b
      same = canonical a b

    z-add : ∀ a b → short (Z a) ▷ short (Z b) ≈ short (Z (a +θ b))
    z-add a b = trans (sym (Had.pair (Had.twice (short (Z a))) (Had.twice (short (Z b)))))
      (trans (Had.exchange (x-add a b)) (Had.twice (short (Z (a +θ b)))))

    -- Fusion and one full turn suffice to transport any periodic
    -- family along the arithmetic witnesses above.
    private
      module Periodic {k : ℕ} (f : Angle → End k)
                      (add : ∀ a b → f a ▷ f b ≈ f (a +θ b))
                      (full : f τ ≈ id) where
        strip : ∀ n a → f (turns n a) ≈ f a
        strip 0 a = refl
        strip (suc n) a = trans (sym (add (turns n a) τ))
          (trans (seq (strip n a) full) T.right-unit)

        change : ∀ {a b} → a ≈θ b → f a ≈ f b
        change {a} {b} eq with representatives eq
        ... | n , m , witness = trans (sym (strip n a))
          (Eq.subst (λ t → f t ≈ f b) (Eq.sym witness) (strip m b))

    -- Prove the scalar statement already at width zero. Padding gives
    -- the one-wire version used by Local.Requirements.
    scalar-label : ∀ {a b} → a ≈θ b → box (Q.scalar a) ≈ box (Q.scalar b)
    scalar-label = Periodic.change (λ a → box (Q.scalar a))
                     (λ a b → axiom (ax (p+ a b))) (axiom (ax p))

    p-label : ∀ {a b} → a ≈θ b → short (P a) ≈ short (P b)
    p-label eq = par (scalar-label eq) refl

    z-label : ∀ {a b} → a ≈θ b → short (Z a) ≈ short (Z b)
    z-label = Periodic.change (λ a → short (Z a)) z-add (axiom (ax z-period))
