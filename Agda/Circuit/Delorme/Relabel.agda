{-# OPTIONS --safe --cubical-compatible #-}

-- The triangular identity on wires 2→1, 3→1 and 2→3 can equally be
-- drawn on wires 1→3, 2→3 and 1→2. Verify this cyclic relabelling with
-- the explicit swaps of the forward-CX signature.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Relabel (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Product.Base using (_×_)
open import Circuit.Delorme.Language A neg half π using (Angle)
import Circuit.Delorme.Circuit A neg half π S as Code
open Code using (module C ; End)
open C using (id ; _⊗_ ; _▷_)
open import Circuit.Delorme.Thesis A neg half π S
import Circuit.Delorme.Distance as Distance
import Circuit.Delorme.Two as Two

module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle) where
  open Theory Euler using (module T ; module Prior ; wire ; nested ; swap² ; lift²)
  open T using (_≈_ ; refl ; seq ; par ; trans ; sym ; axiom ; assoc ; left-unit ;
                right-unit ; interchange ; tensor-id)
  open Two.With A neg half π S Euler using (D ; cx² ; turn-back ; σ²)

  x y s t u v w : End 3
  x = CX ⊗ id {1}
  y = id {1} ⊗ CX
  s = σ ⊗ id {1}
  t = id {1} ⊗ σ
  u = D ⊗ id {1}
  v = id {1} ⊗ D
  w = s ▷ v ▷ s

  W : Set
  W = u ▷ w ▷ y ▷ w ▷ y ≈ id

  private
    module S₀ = Prior.Around s (swap² 0)
    module T₀ = Prior.Around t (lift² σ²)

    rotate : End 3 → End 3
    rotate f = T₀.wrap (S₀.wrap f)

    pair : ∀ {a b c d} → rotate a ≈ c → rotate b ≈ d → rotate (a ▷ b) ≈ c ▷ d
    pair p q = trans (T₀.exchange (S₀.pair refl refl)) (T₀.pair p q)

    -- cross 2 first moves wire 3 to the front, then the reverse
    -- route restores all three wires.
    cycle : rotate y ≈ x
    cycle = trans (seq refl (trans assoc (seq refl assoc)))
      (trans (sym assoc) (trans (sym assoc)
        (trans (seq (sym forward) refl) (trans assoc
          (trans (seq refl (nested (lift² σ²) (swap² 0))) right-unit)))))
      where
        one : cross 1 ≈ σ
        one = trans (seq tensor-id (axiom (wire (right σ)))) left-unit
        two : cross 2 ≈ t ▷ s
        two = seq (par refl one) refl
        forward : x ▷ (t ▷ s) ≈ (t ▷ s) ▷ y
        forward = trans (seq refl (sym two)) (trans (axiom (wire (natural CX))) (seq two refl))

    to-y : rotate w ≈ y
    to-y = trans (T₀.exchange (S₀.twice v)) (trans (seq refl (sym interchange))
      (trans (sym interchange) (par (trans (seq refl left-unit) left-unit) turn-back)))

    to-far : rotate u ≈ S₀.wrap y
    to-far = trans (T₀.exchange local)
      (trans (T₀.exchange (sym cycle)) (T₀.twice (S₀.wrap y)))
      where
        local : S₀.wrap u ≈ x
        local = trans (seq refl (sym interchange))
          (trans (sym interchange) (par turn-back (trans (seq refl left-unit) left-unit)))

    shifted : W → S₀.wrap y ▷ y ▷ x ▷ y ▷ x ≈ id
    shifted p = trans (sym (pair to-far (pair to-y (pair cycle (pair to-y cycle)))))
      (trans (T₀.exchange (S₀.exchange p))
        (trans (T₀.exchange (trans (seq refl left-unit) (swap² 0)))
               (trans (seq refl left-unit) (lift² σ²))))

    inverse : (y ▷ x ▷ y ▷ x) ▷ (x ▷ y ▷ x ▷ y) ≈ id
    inverse = trans (seq (sym assoc) (sym assoc)) (nested cancel cancel)
      where
        cancel : (y ▷ x) ▷ (x ▷ y) ≈ id
        cancel = nested (lift² cx²) (trans (sym interchange) (trans (par cx² left-unit) tensor-id))

  bridge : W → Distance.With.Bridge A neg half π S Euler
  bridge p = trans (sym left-unit) (trans (seq (sym (shifted p)) refl)
    (trans assoc (trans (seq refl inverse) right-unit)))
