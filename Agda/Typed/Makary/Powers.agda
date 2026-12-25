------------------------------------------------------------------------
-- Presentations of groups
--
-- Powers of circuits
--
-- The laws of w ^ k used by the diagonal calculus: powers add and
-- multiply, a word of order 8 has its powers modulo 8, powers of
-- commuting words commute, and a power of a conjugate is the conjugate
-- of the power.
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

open import Data.Bool.Base using (Bool)
open import Data.Nat.Base using (ℕ)
module Typed.Makary.Powers (κ₀ : ℕ) (aff : Bool) where

open import Data.Nat using (ℕ ; zero ; suc ; _+_ ; _*_ ; _%_ ; _/_ ; NonZero)
open import Data.Nat.DivMod using (m≡m%n+[m/n]*n)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_)
open import Word.Base using (ε ; _•_ ; _^_)

open import Notations using (₁₊)

open import Typed.Makary.Syntactics κ₀ aff
open import Typed.Makary.Units κ₀ aff
open import Typed.Makary.Reasoning κ₀ aff
open import Typed.Makary.Inverse κ₀ aff using (_⁻¹ ; module Inv)

open import Typed.Makary.Arithmetic κ₀ aff public using (↑-pow ; module Law)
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
