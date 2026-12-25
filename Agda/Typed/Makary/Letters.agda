{-# OPTIONS --cubical-compatible --safe #-}

open import Data.Bool.Base using (Bool)
open import Data.Nat.Base using (ℕ)
module Typed.Makary.Letters (κ₀ : ℕ) (aff : Bool) where

open import Data.Nat using (ℕ)
open import Data.Product using (_,_)
open import Word.Base using (Word ; WRel ; [_]ʷ ; ε ; _•_ ; _^_)

open import Notations using (₁₊ ; ₂₊ ; ₃₊ ; ₄₊)
open import Presentation.GroupLike using (Grouplike)

import Circuit.Prop
import Presentation.Base as PB
import Presentation.Properties as PP
import Relation.Binary.PropositionalEquality as Eq

private
  variable
    n : ℕ

------------------------------------------------------------------------
-- Gates

-- The scalar and X exist only in the affine family.
open import Data.Bool.Base using (Bool ; true ; false) renaming (T to IsAffine)
data Gate : ℕ → Set where
  ω-gate : IsAffine aff → Gate 0
  X-gate : IsAffine aff → Gate 1
  T-gate : Gate 1
  CNOT-gate SWAP-gate : Gate 2

private module SC = Circuit.Prop Gate SWAP-gate

open SC public
  using ( Gen ; gate₀ ; gate₁ ; gate₂ ; Circuit
        ; _↥ ; _↑ ; _↓ ; _↥ᵏ_ ; _↑ᵏ_ ; _↓ᵏ_ ; _↧ᵏ_
        ; _Sym,_===_ ; σ-inv ; σ-nat₁ ; σ-nat₂ ; σ-nat₃ )

pattern ω-gen a = gate₀ (ω-gate a)
pattern X-gen a = gate₁ (X-gate a)
pattern T-gen    = gate₁ T-gate
pattern CNOT-gen = gate₂ CNOT-gate
pattern SWAP-gen = gate₂ SWAP-gate

-- The generators as one-letter circuits.
scalar : IsAffine aff → Circuit n
scalar a = [ ω-gen a ]ʷ

flip-bit : IsAffine aff → Circuit (₁₊ n)
flip-bit a = [ X-gen a ]ʷ

T : Circuit (₁₊ n)
T = [ T-gen ]ʷ

CNOT SWAP : Circuit (₂₊ n)
CNOT = [ CNOT-gen ]ʷ
SWAP = [ SWAP-gen ]ʷ

------------------------------------------------------------------------
-- Derived gates (Definition 3.2)
--
-- U = CNOT · T · CNOT with T on the target: the phase ω^(x₀ ⊕ x₁).
-- V = CNOT₂₁ · CNOT₁₀ · T₀ · CNOT₁₀ · CNOT₂₁: the phase ω^(x₀ ⊕ x₁ ⊕ x₂).

U : Circuit (₂₊ n)
U = CNOT • T • CNOT

V : Circuit (₃₊ n)
V = CNOT ↑ • CNOT • T • CNOT • CNOT ↑

------------------------------------------------------------------------
-- Gates on non-adjacent wires
--
-- Conjugated by the swaps that bring their wires together.  Subscripts
-- list the wires the gate acts on, from the bottom.

-- CNOT with control wire 2 and target wire 0 (the left side of R₆).
CNOT₂₀ : Circuit (₃₊ n)
CNOT₂₀ = SWAP • CNOT ↑ • SWAP


CX01 : Circuit (₂₊ n)
CX01 = SWAP • CNOT • SWAP

