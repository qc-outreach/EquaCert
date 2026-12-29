{-# OPTIONS --safe --cubical-compatible #-}

-- Change basis on the first wire in the three-wire CZ identity.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Three (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Circuit.Delorme.Language A neg half π using (Angle)
open import Data.Product.Base using (_×_)
import Circuit.Delorme.Circuit A neg half π S as Code
open Code using (module C ; End)
open C using (id ; _▷_ ; _⊗_)
open import Circuit.Delorme.Thesis A neg half π S using (module Theory ; σ ; H ; CX ; regroup)
import Circuit.Delorme.Target A neg half π S as Target
import Circuit.Delorme.Two A neg half π S as Two

module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle) where
  open Theory Euler
  open T using (_≈_ ; refl ; seq ; par ; trans ; sym ; axiom ; assoc ; left-unit ; right-unit)
  open Two.With Euler using (D ; HH)

  y s u v w CZab CZat : End 3
  y = id {1} ⊗ CX
  s = σ ⊗ id {1}
  u = D ⊗ id {1}
  v = id {1} ⊗ D
  w = s ▷ v ▷ s
  CZab = Target.cz 0 ⊗ id {1}
  CZat = s ▷ id {1} ⊗ Target.cz 0 ▷ s

  Premise W : Set
  Premise = CZab ▷ CZat ▷ y ▷ CZat ▷ y ≈ id
  W = u ▷ w ▷ y ▷ w ▷ y ≈ id

  private
    first middle : End 3
    first = H ⊗ id {2}
    middle = id {1} ⊗ H ⊗ id {1}

    first² : first ▷ first ≈ id
    first² = trans (sym T.interchange)
      (trans (par (axiom (ax hh)) left-unit) T.tensor-id)

    module Change = Prior.Around first first²
    module Cross = Prior.Around s (swap² 0)

    -- The H on the control combines with the H on the target of CZ.
    reverse : H ⊗ id {1} ▷ Target.cz 0 ▷ H ⊗ id {1} ≈ D
    reverse = trans (seq refl assoc) (trans (seq refl (seq refl assoc))
      (trans (sym assoc) (seq join (seq refl opposite))))
      where
      join : H ⊗ id {1} ▷ id {1} ⊗ H ≈ HH
      join = trans (sym T.interchange) (par right-unit left-unit)

      opposite : id {1} ⊗ H ▷ H ⊗ id {1} ≈ HH
      opposite = trans (sym T.interchange) (par left-unit right-unit)

    -- Convert the two idle wires into a single idle block.
    grouped : (H ⊗ id {1}) ⊗ id {1} ≈ first
    grouped = trans (axiom (wire (regroup H (id {1}) (id {1})))) (par refl T.tensor-id)

    ab : Change.wrap CZab ≈ u
    ab = trans (seq (sym grouped) (seq refl (sym grouped)))
      (trans (seq refl (sym T.interchange))
       (trans (sym T.interchange)
              (par reverse (trans (seq refl left-unit) left-unit))))

    -- Transporting the first H through the swap puts it on wire two.
    moved : Cross.wrap middle ≈ first
    moved = trans (seq refl (slide-padded 1 H)) (Cross.remove _)

    bt : middle ▷ id {1} ⊗ Target.cz 0 ▷ middle ≈ v
    bt = trans (seq refl (sym T.interchange))
      (trans (sym T.interchange) (par (trans (seq refl left-unit) left-unit) reverse))

    at : Change.wrap CZat ≈ w
    at = trans (sym (Cross.pair moved (Cross.pair refl moved))) (Cross.exchange bt)

    distant : Change.wrap y ≈ y
    distant = trans (sym assoc) (trans (seq (T.commute H CX) refl)
      (trans assoc (trans (seq refl first²) right-unit)))

  derive : Premise → W
  derive proof = trans (sym (Change.pair ab
     (Change.pair at (Change.pair distant (Change.pair at distant)))))
     (trans (Change.exchange proof) (trans (seq refl left-unit) first²))
