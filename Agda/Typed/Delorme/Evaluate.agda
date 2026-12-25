{-# OPTIONS --safe --cubical-compatible #-}

open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Typed.Delorme.Evaluate (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Typed.Delorme.Language A neg half π
open import Data.Product using (Σ ; _×_ ; _,_ ; ∃ ; ∃₂ ; proj₁ ; proj₂)

open import Typed.Matrices S
import Typed.Qubit
module Q = Typed.Qubit S A

module Sem (coeff : Q.Coefficients) where
  module QS = Q.Semantics coeff
  open QS using (image)

  -- Matrices in this library use input-first indices and time order.
  eval : W → Mat 1 1
  eval ε = δ
  eval [ phase a ]ʷ = image (Q.scalar a) ⊠ δ
  eval [ z a ]ʷ = image (Q.P a)
  eval [ x a ]ʷ = image Q.H ≫ image (Q.P a) ≫ image Q.H
  eval [ rx a ]ʷ = eval (P (neg (half a))) ≫ eval (X a)
  eval (u • v) = eval u ≫ eval v

  infix 4 _≃_
  _≃_ : W → W → Set
  u ≃ v = eval u ∼ eval v
