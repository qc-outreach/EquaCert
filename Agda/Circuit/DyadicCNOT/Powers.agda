-- Powers of conjugates and the arithmetic of circuit powers.
{-# OPTIONS --cubical-compatible --safe #-}

open import Data.Bool.Base using (Bool)
open import Data.Nat.Base using (ℕ)
module Circuit.DyadicCNOT.Powers (κ₀ : ℕ) (aff : Bool) where

open import Data.Nat using (ℕ ; zero ; suc ; _+_ ; _*_ ; _%_ ; _/_ ; NonZero)
open import Data.Nat.DivMod using (m≡m%n+[m/n]*n)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_)
open import Word.Base using (ε ; _•_ ; _^_)

open import Notations using (₁₊)

open import Circuit.DyadicCNOT.Syntactics κ₀ aff
open import Circuit.DyadicCNOT.Units κ₀ aff
open import Circuit.DyadicCNOT.Reasoning κ₀ aff
open import Circuit.DyadicCNOT.Inverse κ₀ aff using (_⁻¹ ; module Inv)

open import Circuit.DyadicCNOT.Arithmetic κ₀ aff public using (↑-pow ; module Law)
module Pow (n : ℕ) where
  open Width n
  open Law n public
  -- The power of a conjugate.
  pow-conj : (ρ X : Circuit n) (k : ℕ) → (ρ ⁻¹ • X • ρ) ^ k ≈ ρ ⁻¹ • X ^ k • ρ
  pow-conj ρ X zero = sym (trans (back _ left-unit) (Inv.inverseˡ n))
  pow-conj ρ X (suc zero) = refl
  pow-conj ρ X (suc (suc k)) = begin
    (ρ ⁻¹ • X • ρ) • (ρ ⁻¹ • X • ρ) ^ suc k
      ≈⟨ back _ (pow-conj ρ X (suc k)) ⟩
    (ρ ⁻¹ • X • ρ) • ρ ⁻¹ • X ^ suc k • ρ
      ≈⟨ by-passoc ((□ • □ • □) • □ • □ • □) (□ • □ • (□ • □) • □ • □) Eq.refl ⟩
    ρ ⁻¹ • X • (ρ • ρ ⁻¹) • X ^ suc k • ρ
      ≈⟨ back _ (back _ (trans (front _ (Inv.inverseʳ n)) left-unit)) ⟩
    ρ ⁻¹ • X • X ^ suc k • ρ
      ≈⟨ back _ (sym assoc) ⟩
    ρ ⁻¹ • (X • X ^ suc k) • ρ ∎

-- Powers one wire up.
