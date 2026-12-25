{-# OPTIONS --safe --without-K #-}

-- Makary, Minimum Presentations of Real and Complex Clifford Operators.
-- All widths, including width zero. Equality includes the global phase.
module Typed.Makary where

open import Data.Nat.Base using (ℕ)
import Examples.Groups.Real-Clifford.MainTheorem as R
import Examples.Groups.Qubit-Clifford.MainTheorem as C
import Typed.Makary.Real as Real
import Typed.Makary.Complex as Complex
import Typed.Makary.RealTheorem as RT
import Typed.Makary.ComplexTheorem as CT

-- Propositions 3.1 and 3.2. Ten real rules and eight complex rules.
-- These words follow the order of matrix multiplication.
ordered-real : ∀ {n : ℕ} {u v : R.Circuit n} →
  R.⟦ u ⟧ R.≈ᵁ R.⟦ v ⟧ → n Real.⊢ u ≈ v
ordered-real = RT.complete

ordered-real-sound : ∀ {n : ℕ} {u v : R.Circuit n} →
  n Real.⊢ u ≈ v → R.⟦ u ⟧ R.≈ᵁ R.⟦ v ⟧
ordered-real-sound = RT.sound

ordered-complex : ∀ {n : ℕ} {u v : C.Circuit n} →
  C.⟦ u ⟧ C.≈ᵁ C.⟦ v ⟧ → n Complex.⊢ u ≈ v
ordered-complex = CT.complete

ordered-complex-sound : ∀ {n : ℕ} {u v : C.Circuit n} →
  n Complex.⊢ u ≈ v → C.⟦ u ⟧ C.≈ᵁ C.⟦ v ⟧
ordered-complex-sound = CT.sound
