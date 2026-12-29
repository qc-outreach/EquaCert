{-# OPTIONS --safe --cubical-compatible #-}

-- Derivations using the original gate alphabet. In particular neither
-- the orientation of CX nor symmetry of a parity phase is a circuit axiom.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Two (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Circuit.Delorme.Language A neg half π
open import Data.Product.Base using (_×_)
import Circuit.Delorme.Circuit A neg half π S as Code
open Code using (module C ; End ; short)
open C using (id ; _▷_ ; _⊗_)
open import Circuit.Delorme.Thesis A neg half π S using (module Theory ; σ ; H ; CX ; involution)
import Circuit.Delorme.Local A neg half π S as Local
import Circuit.Delorme.Placement A neg half π S as Place
open import Circuit.Delorme.Step A neg half π using (U ; V)
import Circuit.Delorme.Derivation A neg half π S as Derivation

module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle) where
  open Theory Euler
  open T using (_≈_ ; refl ; seq ; par ; trans ; sym ; axiom ; assoc ; left-unit ; right-unit)
  open Derivation.At using (read)
  open Local.With Euler public using (cx²)

  D HH : End 2
  D = Place.reverse-CX 0
  HH = H ⊗ H

  σ² : σ ▷ σ ≈ id
  σ² = axiom (wire involution)

  HH² : HH ▷ HH ≈ id
  HH² = trans (sym T.interchange)
    (trans (par (axiom (ax hh)) (axiom (ax hh))) T.tensor-id)

  module Conjugate (f : End 2) (square : f ▷ f ≈ id) where
    open Prior.Around f square public

    triple : ∀ {a b c u v w} → wrap a ≈ u → wrap b ≈ v → wrap c ≈ w
           → wrap (a ▷ b ▷ c) ≈ u ▷ v ▷ w
    triple pa pb pc = pair pa (pair pb pc)

    commute : ∀ {g} → wrap g ≈ g → f ▷ g ≈ g ▷ f
    commute proof = trans (sym right-unit) (trans (seq refl (sym square))
      (trans assoc (trans (seq refl (sym assoc))
        (trans (sym assoc) (seq proof refl)))))

    fixed : ∀ {g} → f ▷ g ≈ g ▷ f → wrap g ≈ g
    fixed proof = trans (sym assoc) (trans (seq proof refl)
      (trans assoc (trans (seq refl square) right-unit)))

    unit : wrap id ≈ id
    unit = trans (seq refl left-unit) square

  module Swap = Conjugate σ σ²
  module Both = Conjugate HH HH²
  module Down = Conjugate CX cx²

  D² : D ▷ D ≈ id
  D² = trans (sym (Both.pair refl refl)) (trans (Both.exchange cx²) Both.unit)

  module Up = Conjugate D D²

  swap-right : ∀ (f : End 1) → Swap.wrap (id {1} ⊗ f) ≈ f ⊗ id {1}
  swap-right f = trans (seq refl (slide-one f)) (Swap.remove _)

  swap-left : ∀ (f : End 1) → Swap.wrap (f ⊗ id {1}) ≈ id {1} ⊗ f
  swap-left f = trans (Swap.exchange (sym (swap-right f))) (Swap.twice _)

  swap-tensor : ∀ (f g : End 1) → Swap.wrap (f ⊗ g) ≈ g ⊗ f
  swap-tensor f g = trans (Swap.exchange split)
    (trans (Swap.pair (swap-left f) (swap-right g))
           (trans (sym T.interchange) (par left-unit right-unit)))
    where
    split : f ⊗ g ≈ f ⊗ id {1} ▷ id {1} ⊗ g
    split = trans (sym (par right-unit left-unit)) T.interchange

  -- Swapping the wires preserves H ⊗ H. Conversely, conjugation by
  -- H ⊗ H preserves the swap, exchanging the two directions of CX.
  hh-swap : Both.wrap σ ≈ σ
  hh-swap = Both.fixed (sym (Swap.commute (swap-tensor H H)))

  dcd : D ▷ CX ▷ D ≈ σ
  dcd = trans (sym (Both.triple refl (Both.twice CX) refl)) hh-swap

  turn : σ ▷ CX ▷ σ ≈ D
  turn = trans (sym (Down.triple refl (Down.remove CX) refl))
               (trans (Down.exchange dcd) (Down.twice D))

  turn-back : σ ▷ D ▷ σ ≈ CX
  turn-back = trans (Swap.exchange (sym turn)) (Swap.twice CX)

  -- A phase on the control commutes with either orientation of CX.
  reverse-phase : ∀ a → Up.wrap (id {1} ⊗ short (Z a)) ≈ id {1} ⊗ short (Z a)
  reverse-phase a = trans (sym (Swap.triple turn (swap-left (short (Z a))) turn))
    (trans (Swap.exchange (axiom (ax (cx-phase a)))) (swap-left (short (Z a))))

  -- Change basis on both wires to obtain an X phase on the target.
  change-axis : ∀ a → Both.wrap (id {1} ⊗ short (Z a)) ≈ id {1} ⊗ short (X a)
  change-axis a = trans (seq refl (sym T.interchange))
    (trans (sym T.interchange)
           (par (trans (seq refl left-unit) (axiom (ax hh))) refl))

  axis : ∀ a → read 0 (V (X a)) ≈ read 0 (U (X a))
  axis a = trans (sym (Both.triple (Both.twice CX) (change-axis a) (Both.twice CX)))
    (trans (Both.exchange (reverse-phase a)) (change-axis a))

  -- Inserting D on both sides of Z does not change it. Conjugate that
  -- identity by CX to obtain the symmetry of the two-wire parity phase.
  parity-invariant : ∀ a → Swap.wrap (read 0 (V (Z a))) ≈ read 0 (V (Z a))
  parity-invariant a = trans (sym (Down.triple refl refl refl))
                              (Down.exchange (reverse-phase a))

  parity : ∀ a → Down.wrap (id {1} ⊗ short (Z a)) ≈ Up.wrap (short (Z a) ⊗ id {1})
  parity a = trans (sym (parity-invariant a)) (Swap.triple turn (swap-right (short (Z a))) turn)

  commuteZ : ∀ a b → read 0 (V (Z a) • U (Z b)) ≈ read 0 (U (Z b) • V (Z a))
  commuteZ a b = trans (seq (parity a) refl)
    (trans (product through (product (T.commute (short (Z a)) (short (Z b))) through))
           (seq refl (sym (parity a))))
    where
    through = Up.commute (reverse-phase b)
    product : ∀ {f g k : End 2} → f ▷ k ≈ k ▷ f → g ▷ k ≈ k ▷ g →
              (f ▷ g) ▷ k ≈ k ▷ f ▷ g
    product fg gk = trans assoc (trans (seq refl gk)
      (trans (sym assoc) (trans (seq fg refl) assoc)))
