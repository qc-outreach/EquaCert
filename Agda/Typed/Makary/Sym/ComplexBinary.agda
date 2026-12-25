{-# OPTIONS --safe --without-K #-}

-- Makary, Proposition 6.1. All the equations below are derived in
-- the seven-rule PROP. Indices count letters from zero.
module Typed.Makary.Sym.ComplexBinary where

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using ([] ; _∷_)
import Relation.Binary.PropositionalEquality as E
open import Notations using (₁₊ ; ₂₊ ; ₃₊)
open import Typed.Makary.Sym.Complex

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
  ∷ rw 2 C2
  ∷ rw 0 (lift⁼ C2)
  ∷ []) E.refl

-- A right inverse for CZ follows from the second binary axiom.
inverse : Eqn (₂₊ n)
inverse = derive
  (o ∷ b ↥ ∷ b ↥ ∷ b ↥ ∷ h ↥ ∷ b ↥ ∷ b ↥ ∷ b ↥ ∷ b ∷ b ∷ b ∷ cz ∷ h ↥ ∷ b ↥ ∷ b ↥ ∷ b ↥ ∷ cz ∷ h ↥ ∷ cz ∷ [])
  ([])
  ( rw 11 BC
  ∷ rw 8 C3
  ∷ rw 5 (lift⁼ C3)
  ∷ rw 4 (lift⁼ C2)
  ∷ rw 1 (lift⁼ C3)
  ∷ rw 0 C1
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

C5 : Eqn (₂₊ n)
C5 = derive
  (cz ∷ cz ∷ [])
  ([])
  ( rw 0 (sym⁼ parallel²)
  ∷ rw 2 (sym⁼ inverse)
  ∷ rw 20 overlap-B
  ∷ rw 2 inverse
  ∷ rw 0 parallel²
  ∷ []) E.refl

-- The symmetry is a word in the ordered generators.
crossing : Eqn (₂₊ n)
crossing = derive
  (h ↥ ∷ h ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ [])
  (t ∷ [])
  ( rw 0 B0
  ∷ rw 1 C5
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
  ∷ rw 1 C2
  ∷ rw 0 Ht
  ∷ rw 1 C2
  ∷ []) E.refl

-- CZ is symmetric as a consequence, including on ordered inputs.
reflection² : Eqn (₂₊ n)
reflection² = derive
  (t ∷ cz ∷ t ∷ cz ∷ [])
  ([])
  ( rw 2 (sym⁼ B0)
  ∷ rw 0 (sym⁼ B0)
  ∷ rw 6 parallel²
  ∷ rw 5 C5
  ∷ rw 3 parallel²
  ∷ rw 2 C5
  ∷ rw 0 parallel²
  ∷ []) E.refl

exchange : Eqn (₂₊ n)
exchange = derive
  (cz ∷ t ∷ [])
  (t ∷ cz ∷ [])
  ( rw 2 (sym⁼ reflection²)
  ∷ rw 1 tt₀
  ∷ rw 0 C5
  ∷ []) E.refl

-- Recover C10 and use the symmetry to recover C11.
C10 : Eqn (₂₊ n)
C10 = derive
  (cz ∷ h ↥ ∷ cz ∷ [])
  (b ↥ ∷ h ↥ ∷ cz ∷ b ↥ ∷ b ∷ h ↥ ∷ b ↥ ∷ o ∷ o ∷ o ∷ o ∷ o ∷ o ∷ o ∷ [])
  ( rw 0 (sym⁼ (lift⁼ C3))
  ∷ rw 1 (sym⁼ (lift⁼ C2))
  ∷ rw 2 (sym⁼ C5)
  ∷ rw 3 BC
  ∷ perm (b ↥ ∷ h ↥ ∷ cz ∷ b ↥ ∷ b ∷ h ↥ ∷ b ↥ ∷ o ∷ o ∷ o ∷ o ∷ o ∷ o ∷ o ∷ [])
  ∷ []) E.refl

C11 : Eqn (₂₊ n)
C11 = derive
  (cz ∷ h ∷ cz ∷ [])
  (b ∷ h ∷ cz ∷ b ↥ ∷ b ∷ h ∷ b ∷ o ∷ o ∷ o ∷ o ∷ o ∷ o ∷ o ∷ [])
  ( rw 3 (sym⁼ tt₀)
  ∷ rw 2 exchange
  ∷ rw 1 ht
  ∷ rw 0 exchange
  ∷ rw 1 C10
  ∷ rw 0 (sym⁼ bt)
  ∷ rw 1 (sym⁼ ht)
  ∷ rw 2 (sym⁼ exchange)
  ∷ rw 3 (sym⁼ bt)
  ∷ rw 4 (sym⁼ Bt)
  ∷ rw 5 (sym⁼ ht)
  ∷ rw 6 (sym⁼ bt)
  ∷ perm (b ∷ h ∷ cz ∷ b ∷ b ↥ ∷ h ∷ b ∷ o ∷ t ∷ o ∷ o ∷ o ∷ o ∷ o ∷ o ∷ t ∷ [])
  ∷ perm (b ∷ h ∷ cz ∷ b ∷ b ↥ ∷ h ∷ b ∷ o ∷ o ∷ t ∷ o ∷ o ∷ o ∷ o ∷ o ∷ t ∷ [])
  ∷ perm (b ∷ h ∷ cz ∷ b ∷ b ↥ ∷ h ∷ b ∷ o ∷ o ∷ o ∷ t ∷ o ∷ o ∷ o ∷ o ∷ t ∷ [])
  ∷ perm (b ∷ h ∷ cz ∷ b ∷ b ↥ ∷ h ∷ b ∷ o ∷ o ∷ o ∷ o ∷ t ∷ o ∷ o ∷ o ∷ t ∷ [])
  ∷ perm (b ∷ h ∷ cz ∷ b ∷ b ↥ ∷ h ∷ b ∷ o ∷ o ∷ o ∷ o ∷ o ∷ t ∷ o ∷ o ∷ t ∷ [])
  ∷ perm (b ∷ h ∷ cz ∷ b ∷ b ↥ ∷ h ∷ b ∷ o ∷ o ∷ o ∷ o ∷ o ∷ o ∷ t ∷ o ∷ t ∷ [])
  ∷ perm (b ∷ h ∷ cz ∷ b ∷ b ↥ ∷ h ∷ b ∷ o ∷ o ∷ o ∷ o ∷ o ∷ o ∷ o ∷ t ∷ t ∷ [])
  ∷ rw 14 tt₀
  ∷ perm (b ∷ h ∷ cz ∷ b ↥ ∷ b ∷ h ∷ b ∷ o ∷ o ∷ o ∷ o ∷ o ∷ o ∷ o ∷ [])
  ∷ []) E.refl
