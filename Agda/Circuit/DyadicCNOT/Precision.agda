{-# OPTIONS --safe --cubical-compatible #-}
open import Data.Nat.Base using (ℕ)
module Circuit.DyadicCNOT.Precision (κ₀ : ℕ) where

open import Data.Nat.Base using (zero ; suc ; _+_ ; _*_ ; _^_)
open import Data.Nat.Properties using (+-identityʳ)
open import Relation.Binary.PropositionalEquality as E using (_≡_)

-- Keep positivity visible to Agda. The user-facing precision is κ₀ + 2.
pred₂ : ℕ → ℕ
pred₂ zero = 0
pred₂ (suc n) = pred₂ n + suc (pred₂ n)

p₂ : ℕ → ℕ
p₂ n = suc (pred₂ n)

power-two : ∀ i → p₂ i ≡ 2 ^ i
power-two zero = E.refl
power-two (suc i) = E.cong₂ _+_ (power-two i)
  (E.trans (power-two i) (E.sym (+-identityʳ (2 ^ i))))

level half M predecessor : ℕ
level = suc (suc κ₀)
half = p₂ (suc κ₀)
M = p₂ level
predecessor = pred₂ level
