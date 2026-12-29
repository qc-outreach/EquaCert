{-# OPTIONS --safe --cubical-compatible #-}

open import Algebra.Bundles using (Monoid)
open import Level using (0ℓ)
module Circuit.Delorme.Cancel (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A) where

open import Circuit.Delorme.Language A neg half π
open import Circuit.Delorme.Step A neg half π
open import Data.Product using (_×_ ; _,_)
open import Data.Sum using (_⊎_ ; inj₁ ; inj₂)
open import Word.Base using (WRel)

-- Delorme, Proposition 3.31. The semantic part of the proof supplies the
-- two possible angle pairs. This part uses only the smaller derivation,
-- periodicity of Z, its zero law and the step presentation.
module Reduce (Lower : WRel Gate) where
  open Layer Lower

  cancel : (z0 : Lower (Z zeroθ) ε)
         → (zcong : ∀ {s t} → s ≈θ t → Lower (Z s) (Z t))
         → ∀ a b t c → Lower (b • Z t • c) ε
         → ((a ≈θ zeroθ) × (t ≈θ zeroθ) ⊎ (a ≈θ π) × (t ≈θ π))
         → abc a b t c ≈ ε
  cancel z0 zcong a b t c low split =
    trans (sym assoc)
    (trans (cong (sym (axiom (gu a b))) refl)
    (trans assoc
    (trans (cong refl (trans (sym assoc) (cong (correct split) refl)))
    (trans (cong refl (axiom (useq (Z t) c)))
    (trans (axiom (useq b (Z t • c)))
    (trans (axiom (ucong low)) (axiom uunit)))))))
    where
    at-zero : G zeroθ • V (Z zeroθ) ≈ U (Z zeroθ)
    at-zero =
      trans (cong (axiom gunit) (axiom (vcong z0)))
      (trans left-unit
      (trans (axiom vunit) (sym (trans (axiom (ucong z0)) (axiom uunit)))))

    at-angle : ∀ {s} → a ≈θ s → t ≈θ s → G s • V (Z s) ≈ U (Z s)
             → G a • V (Z t) ≈ U (Z t)
    at-angle p q e =
      trans (cong (axiom (gperiod p)) (axiom (vcong (zcong q))))
            (trans e (sym (axiom (ucong (zcong q)))))

    correct : (a ≈θ zeroθ) × (t ≈θ zeroθ) ⊎ (a ≈θ π) × (t ≈θ π)
            → G a • V (Z t) ≈ U (Z t)
    correct (inj₁ (p , q)) = at-angle p q at-zero
    correct (inj₂ (p , q)) = at-angle p q (axiom sign)
