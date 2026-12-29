{-# OPTIONS --safe --cubical-compatible #-}

open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Coefficients (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Circuit.Delorme.Language A neg half π
open import Data.Product using (Σ ; _×_ ; _,_ ; ∃ ; ∃₂ ; proj₁ ; proj₂)

open import Data.Sum.Base using (_⊎_)
import Circuit.Delorme.Evaluate A neg half π S as Eval
import Circuit.Delorme.Induction A neg half π as Induction
import Circuit.Delorme.Sound A neg half π S as Sound
import Circuit.Delorme.Detect A neg half π S as Detect
import Circuit.Delorme.Flip A neg half π S as Flip
open Eval using (module Q)
open CommutativeSemiring S

-- The only analytic inputs to the induction are facts about scalars
-- and a fixed, sound one-qubit Euler conversion (Definition 3.6).
module For (coeff : Q.Coefficients)
           (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle) where
  module Sem = Eval.Sem coeff
  module I = Induction.With Euler
  module B = I.B
  module D = Detect.Sem coeff
  module F = Flip.Sem coeff
  module T = Sound.Sem coeff Euler
  open Q.Coefficients coeff renaming (phase to χ)
  open Sem using (_≃_ ; eval)

  record Data : Set where
    field
      conditions : T.Conditions
      faithful : ∀ {a b} → χ a ≈ χ b → a ≈θ b
      inverse : ∀ a → (a +θ neg a) ≈θ zeroθ
      double : ∀ a → (half a +θ half a) ≈θ a
      period : (π +θ π) ≈θ zeroθ
      sign : h * χ π ≈ d
      roots : ∀ t → χ t * χ t ≈ 1# → (t ≈θ zeroθ) ⊎ (t ≈θ π)

  module Build (data₀ : Data) where
    open Data data₀
    open T.Conditions conditions using (respect)
    module V = Sem.QS.V

    comm : ∀ a b → (a +θ b) ≈θ (b +θ a)
    comm a b = faithful (trans (addition a b) (trans (*-comm _ _) (sym (addition b a))))

    opposite : ∀ t → neg (neg t) ≈θ t
    opposite t = M.trans (M.sym (M.identityˡ _))
      (M.trans (M.∙-cong (M.sym (inverse t)) M.refl)
      (M.trans (M.assoc _ _ _) (M.trans (M.∙-cong M.refl (inverse (neg t))) (M.identityʳ t))))
      where module M = Monoid A

    inverseχ : ∀ a → χ a * χ (neg a) ≈ 1#
    inverseχ a = trans (sym (addition _ _)) (trans (respect (inverse a)) trivial)

    regular : ∀ a r → χ a * r ≈ 0# → r ≈ 0#
    regular a r eq = trans (sym (*-identityˡ r))
      (trans (*-cong (sym (trans (*-comm _ _) (inverseχ a))) refl)
        (trans (*-assoc _ _ _) (trans (*-cong refl eq) (zeroʳ _))))

    observations : D.Observations
    observations = record
      { faithful = faithful ; regular = regular ; sign = sign ; roots = roots
      ; period = trans (sym (addition π π)) (trans (respect period) trivial) }

    instance₀ : B.Model _≃_
    instance₀ = record
      { inverseʳ = inverse ; sound = T.sound conditions ; transitive = V.trans
      ; right-cong = λ p w → V.seq p (V.refl {f = eval w})
      ; detect = D.detect observations }

    base : ∀ {u v} → u ≃ v → u B.≈ v
    base = B.complete instance₀

    inputs : I.Inputs
    inputs = record
      { projections = record
          { comm = comm ; inverseʳ = inverse ; period = period
          ; flip = λ t → base (F.flip observations inverseχ t) }
      ; rotations = record
          { inverseʳ = inverse ; double = double
          ; oppositeZ = λ t → B.trans (base (F.flip observations inverseχ (neg t)))
                         (B.cong B.refl (B.axiom (B.zθ (opposite t))))
          ; oppositeX = λ t → B.trans (base (F.dual observations inverseχ (neg t)))
                         (B.cong B.refl (B.axiom (B.xθ (opposite t)))) }
      ; inverse = B.Proof.inverse instance₀
      ; dual = λ a b c e → base (T.dual conditions a b c e)
      ; split = λ a t p → D.split observations a t (T.sound conditions p) }

    module Proof = I.Proof inputs
