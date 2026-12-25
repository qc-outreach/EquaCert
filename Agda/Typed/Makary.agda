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

-- Proposition 6.1. Seven rules in each symmetric signature. Words in
-- these two modules are in chronological (diagram) order.
import Typed.Makary.Sym.Real as SR
import Typed.Makary.Sym.Complex as SC
import Typed.Makary.Sym.RealTheorem as SRT
import Typed.Makary.Sym.ComplexTheorem as SCT

symmetric-real : ∀ {n : ℕ} {u v : SR.Circuit n} →
  SRT.⟦ u ⟧ R.≈ᵁ SRT.⟦ v ⟧ → n SR.⊢ u ≈ v
symmetric-real = SRT.complete

symmetric-real-sound : ∀ {n : ℕ} {u v : SR.Circuit n} →
  n SR.⊢ u ≈ v → SRT.⟦ u ⟧ R.≈ᵁ SRT.⟦ v ⟧
symmetric-real-sound = SRT.sound

symmetric-complex : ∀ {n : ℕ} {u v : SC.Circuit n} →
  SCT.⟦ u ⟧ C.≈ᵁ SCT.⟦ v ⟧ → n SC.⊢ u ≈ v
symmetric-complex = SCT.complete

symmetric-complex-sound : ∀ {n : ℕ} {u v : SC.Circuit n} →
  n SC.⊢ u ≈ v → SCT.⟦ u ⟧ C.≈ᵁ SCT.⟦ v ⟧
symmetric-complex-sound = SCT.sound
