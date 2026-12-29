{-# OPTIONS --safe --cubical-compatible #-}

-- The two projections are jointly faithful on the whole layer, including
-- words that mix uncontrolled blocks with expanded controlled operations.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Sectors (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Product.Base using (_×_ ; _,_ ; ∃)
open import Data.Bool.Base using (false ; true)
open import Circuit.Delorme.Language A neg half π
open import Circuit.Delorme.Step A neg half π
open import Circuit.Delorme.Projection A neg half π using (sector)
open import Circuit.Delorme.Expand A neg half π using (expand)
open import Circuit.Delorme.Circuit A neg half π S using (module Q)
import Circuit.Delorme.Coefficients as Coeff
import Circuit.Delorme.Induction A neg half π as Induction

module General (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle)
               (facts : Induction.With.Inputs Euler) where
  module Step = Induction.With Euler
  module B = Step.B
  module L = Step.L
  module I = Step.Proof facts
  open Step.Inputs facts using (projections ; inverse ; split)
  open I.R using (enabled ; disabled)
  open B using (_≈_ ; refl ; sym ; trans ; cong ; left-unit ; right-unit ; axiom)
  private variable d e : D

  -- Compression and the sign test do not require d to be an expansion.
  kernel : sector false d ≈ ε → sector true d ≈ ε → d L.≈ ε
  kernel {d} off on with I.C.compress d
  ... | a , b , t , c , reduced = L.trans reduced
    (I.K.cancel (axiom B.z₀) (λ p → axiom (B.zθ p)) a b t c low
      (split a t (I.diagonal a b t c low high)))
    where
      low = trans (sym left-unit) (trans (sym (Step.F.map projections reduced false)) off)
      high = trans (sym (Step.F.map projections reduced true)) on

  -- Select the two projections independently. The correction that changes
  -- u to v runs only when the new control is enabled.
  select : ∀ u v → ∃ λ d → (sector false d ≈ u) × (sector true d ≈ v)
  select u v with inverse u
  ... | i , ui = U u • expand (i • v) ,
    trans (cong refl (disabled (i • v))) right-unit ,
    trans (cong refl (enabled (i • v))) (trans (B.pair ui) left-unit)

  compare : sector false d ≈ sector false e → sector true d ≈ sector true e → d L.≈ e
  compare {d} {e} off on with inverse (sector false e) | inverse (sector true e)
  ... | u , eu | v , ev with select u v
  ... | i , low , high = L.trans (L.sym L.right-unit)
    (L.trans (L.cong L.refl (L.sym ie)) (L.trans (L.sym L.assoc)
      (L.trans (L.cong di L.refl) L.left-unit)))
    where
      ie : i • e L.≈ ε
      ie = kernel {i • e} (trans (cong low refl) (I.other eu)) (trans (cong high refl) (I.other ev))
      di : d • i L.≈ ε
      di = kernel {d • i} (trans (cong off low) eu) (trans (cong on high) ev)

  private
    undo : ∀ a → Z a • Z (neg a) ≈ ε
    undo a = trans (axiom (B.z+ a (neg a)))
      (trans (axiom (B.zθ (Step.F.Facts.inverseʳ projections a))) (axiom B.z₀))

  intertwine-word : ∀ a w → U (Z a) • expand w • U (Z (neg a)) L.≈
                            expand (Z a • w • Z (neg a))
  intertwine-word a w = compare
    (trans (cong refl (trans (cong (disabled w) refl) left-unit))
      (trans (undo a) (sym (disabled (Z a • w • Z (neg a))))))
    (trans (cong refl (cong (enabled w) refl)) (sym (enabled (Z a • w • Z (neg a)))))

  -- Actions supported in complementary sectors commute.
  disjoint : sector true d ≈ ε → sector false e ≈ ε → d • e L.≈ e • d
  disjoint on off = compare
    (trans (cong refl off) (trans right-unit (sym (trans (cong off refl) left-unit))))
    (trans (cong on refl) (trans left-unit (sym (trans (cong refl on) right-unit))))

  commute-word : ∀ a w → (U (Z a) • expand (Z (neg a))) • expand w L.≈
                         expand w • (U (Z a) • expand (Z (neg a)))
  commute-word a w = disjoint (trans (cong refl (enabled (Z (neg a)))) (undo a)) (disabled w)

  intertwine : ∀ a b → U (Z a) • expand (X b) • U (Z (neg a)) L.≈
                       expand (Z a • X b • Z (neg a))
  intertwine a b = intertwine-word a (X b)

  commute : ∀ a b → (U (Z a) • expand (Z (neg a))) • expand (X b) L.≈
                    expand (X b) • (U (Z a) • expand (Z (neg a)))
  commute a b = commute-word a (X b)

module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle)
            (coeff : Q.Coefficients)
            (data₀ : Coeff.For.Data A neg half π S coeff Euler) where
  open General Euler (Coeff.For.Build.inputs A neg half π S coeff Euler data₀) public
