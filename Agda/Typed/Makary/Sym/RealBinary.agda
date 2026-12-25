{-# OPTIONS --safe --without-K #-}

-- Makary, Proposition 6.1. All the equations below are derived in
-- the seven-rule PROP. Indices count letters from zero.
module Typed.Makary.Sym.RealBinary where

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using ([] ; _∷_)
import Relation.Binary.PropositionalEquality as E
open import Notations using (₁₊ ; ₂₊ ; ₃₊)
open import Typed.Makary.Sym.Real

private variable n : ℕ

-- Move a crossing past either endpoint, then both Hadamards.
Ht : Eqn (₂₊ n)
Ht = derive
  (h ↥ ∷ t ∷ [])
  (t ∷ h ∷ [])
  ( rw 0 (sym⁼ tt₀)
  ∷ rw 1 (sym⁼ ht)
  ∷ rw 2 tt₀
  ∷ []) E.refl

Bt : Eqn (₂₊ n)
Bt = derive
  (b ↥ ∷ t ∷ [])
  (t ∷ b ∷ [])
  ( rw 0 (sym⁼ tt₀)
  ∷ rw 1 (sym⁼ bt)
  ∷ rw 2 tt₀
  ∷ []) E.refl

parallel : Eqn (₂₊ n)
parallel = derive
  (h ↥ ∷ h ∷ t ∷ [])
  (t ∷ h ↥ ∷ h ∷ [])
  ( rw 1 ht
  ∷ rw 0 Ht
  ∷ perm (t ∷ h ↥ ∷ h ∷ [])
  ∷ []) E.refl

parallel² : Eqn (₂₊ n)
parallel² = derive
  (h ↥ ∷ h ∷ h ↥ ∷ h ∷ [])
  ([])
  ( perm (h ↥ ∷ h ↥ ∷ h ∷ h ∷ [])
  ∷ rw 2 R3
  ∷ rw 0 (lift⁼ R3)
  ∷ []) E.refl

-- A right inverse for CZ follows from the second binary axiom.
inverse : Eqn (₂₊ n)
inverse = derive
  (b ∷ h ↥ ∷ cz ∷ h ↥ ∷ cz ∷ h ↥ ∷ cz ∷ h ↥ ∷ cz ∷ [])
  ([])
  ( rw 1 BR
  ∷ rw 0 R2
  ∷ []) E.refl

-- Resolve the overlap of B0 with itself, then cancel on the right.
overlap-B : Eqn (₂₊ n)
overlap-B = derive
  (cz ∷ h ↥ ∷ h ∷ cz ∷ cz ∷ [])
  (cz ∷ h ↥ ∷ h ∷ [])
  ( rw 0 (sym⁼ parallel²)
  ∷ rw 8 (sym⁼ parallel²)
  ∷ rw 2 B0
  ∷ rw 3 (sym⁼ parallel²)
  ∷ rw 11 (sym⁼ parallel²)
  ∷ rw 5 B0
  ∷ rw 3 parallel
  ∷ rw 2 tt₀
  ∷ rw 0 parallel²
  ∷ []) E.refl

R5 : Eqn (₂₊ n)
R5 = derive
  (cz ∷ cz ∷ [])
  ([])
  ( rw 0 (sym⁼ parallel²)
  ∷ rw 2 (sym⁼ inverse)
  ∷ rw 10 overlap-B
  ∷ rw 2 inverse
  ∷ rw 0 parallel²
  ∷ []) E.refl

-- The symmetry is a word in the ordered generators.
crossing : Eqn (₂₊ n)
crossing = derive
  (h ↥ ∷ h ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ [])
  (t ∷ [])
  ( rw 0 B0
  ∷ rw 1 R5
  ∷ []) E.refl

crossing-HH : Eqn (₂₊ n)
crossing-HH = derive
  (cz ∷ h ↥ ∷ h ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ [])
  (h ↥ ∷ h ∷ t ∷ [])
  ( rw 0 (sym⁼ parallel²)
  ∷ rw 2 crossing
  ∷ []) E.refl

-- Recover the usual three-CNOT expansion of a swap.
swap-expansion : Eqn (₂₊ n)
swap-expansion = derive
  (h ∷ cz ∷ h ∷ h ↥ ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ h ∷ [])
  (t ∷ [])
  ( perm (h ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ h ∷ [])
  ∷ rw 1 crossing-HH
  ∷ perm (h ↥ ∷ h ∷ h ∷ t ∷ h ∷ [])
  ∷ rw 1 R3
  ∷ rw 0 Ht
  ∷ rw 1 R3
  ∷ []) E.refl

-- CZ is symmetric as a consequence, including on ordered inputs.
reflection² : Eqn (₂₊ n)
reflection² = derive
  (t ∷ cz ∷ t ∷ cz ∷ [])
  ([])
  ( rw 2 (sym⁼ B0)
  ∷ rw 0 (sym⁼ B0)
  ∷ rw 6 parallel²
  ∷ rw 5 R5
  ∷ rw 3 parallel²
  ∷ rw 2 R5
  ∷ rw 0 parallel²
  ∷ []) E.refl

exchange : Eqn (₂₊ n)
exchange = derive
  (cz ∷ t ∷ [])
  (t ∷ cz ∷ [])
  ( rw 2 (sym⁼ reflection²)
  ∷ rw 1 tt₀
  ∷ rw 0 R5
  ∷ []) E.refl

-- Recover R10 and use the symmetry to recover R11.
R10 : Eqn (₂₊ n)
R10 = derive
  (h ↥ ∷ cz ∷ h ↥ ∷ cz ∷ [])
  (cz ∷ h ↥ ∷ cz ∷ h ↥ ∷ b ∷ [])
  ( rw 0 (sym⁼ R5)
  ∷ rw 1 (sym⁼ (lift⁼ R3))
  ∷ rw 2 (sym⁼ R5)
  ∷ rw 3 (sym⁼ (lift⁼ R3))
  ∷ rw 4 BR
  ∷ []) E.refl

R11 : Eqn (₂₊ n)
R11 = derive
  (h ∷ cz ∷ h ∷ cz ∷ [])
  (cz ∷ h ∷ cz ∷ h ∷ b ↥ ∷ [])
  ( rw 4 (sym⁼ tt₀)
  ∷ rw 3 exchange
  ∷ rw 2 ht
  ∷ rw 1 exchange
  ∷ rw 0 ht
  ∷ rw 1 R10
  ∷ rw 0 (sym⁼ exchange)
  ∷ rw 1 (sym⁼ ht)
  ∷ rw 2 (sym⁼ exchange)
  ∷ rw 3 (sym⁼ ht)
  ∷ rw 4 (sym⁼ Bt)
  ∷ rw 5 tt₀
  ∷ []) E.refl

-- R12 is naturality of the crossing written in ordered generators.
R12 : Eqn (₂₊ n)
R12 = derive
  (h ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ [])
  (cz ∷ h ↥ ∷ h ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ h ↥ ∷ [])
  ( rw 1 crossing-HH
  ∷ rw 1 parallel
  ∷ rw 0 ht
  ∷ perm (t ∷ h ↥ ∷ h ∷ h ↥ ∷ [])
  ∷ rw 0 (sym⁼ parallel)
  ∷ rw 0 (sym⁼ crossing-HH)
  ∷ []) E.refl
