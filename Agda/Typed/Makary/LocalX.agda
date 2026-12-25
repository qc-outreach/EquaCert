------------------------------------------------------------------------
-- Presentations of groups
--
-- X past CNOT and SWAP: the local identities of the X column
--
-- An X on the target of a CNOT commutes with it, one on the control
-- copies itself onto the target, and a swap exchanges the wires of the
-- X's in front of it.  Derivations from DX, BX, derived CNOT involutivity, the naturality
-- of the swap for X and the bifunctorial law, found by a breadth-first
-- search over single rewrites.
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

open import Data.Bool.Base using (Bool ; true)
open import Data.Nat.Base using (ℕ)
module Typed.Makary.LocalX (κ₀ : ℕ) where

open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_)
open import Word.Base using (ε ; _•_)

open import Notations using (₂₊)

open import Typed.Makary.AffineLetters κ₀
open import Typed.Makary.Units κ₀ true
open import Typed.Makary.Reasoning κ₀ true

private
  variable
    n : ℕ

-- X on the target.
CNOT-X : (₂₊ n) ⊢ CNOT • X ≈ X • CNOT
CNOT-X {n} = begin
  CNOT • X
    ≈⟨ by-assoc Eq.refl ⟩
  CNOT • (X)
    ≈⟨ back (CNOT) (sym (target)) ⟩
  CNOT • (CNOT • X • CNOT)
    ≈⟨ by-assoc Eq.refl ⟩
  (CNOT • CNOT) • X • CNOT
    ≈⟨ front (X • CNOT) (c²) ⟩
  (ε) • X • CNOT
    ≈⟨ by-assoc Eq.refl ⟩
  X • CNOT ∎
  where open Width (₂₊ n)

-- X on the control.
CNOT-X↑ : (₂₊ n) ⊢ CNOT • X ↑ ≈ X • X ↑ • CNOT
CNOT-X↑ {n} = begin
  CNOT • X ↑
    ≈⟨ by-assoc Eq.refl ⟩
  CNOT • X ↑ • (ε)
    ≈⟨ back (CNOT) (back (X ↑) (sym (c²))) ⟩
  CNOT • X ↑ • (CNOT • CNOT)
    ≈⟨ by-assoc Eq.refl ⟩
  (CNOT • X ↑ • CNOT) • CNOT
    ≈⟨ front (CNOT) (ax (BX tt)) ⟩
  (X ↑ • X) • CNOT
    ≈⟨ front (CNOT) (ax' (comm₁ X-gate X-gen)) ⟩
  (X • X ↑) • CNOT
    ≈⟨ by-assoc Eq.refl ⟩
  X • X ↑ • CNOT ∎
  where open Width (₂₊ n)

CNOT-XX↑ : (₂₊ n) ⊢ CNOT • X • X ↑ ≈ X ↑ • CNOT
CNOT-XX↑ {n} = begin
  CNOT • X • X ↑
    ≈⟨ by-assoc Eq.refl ⟩
  (CNOT • X) • X ↑
    ≈⟨ front (X ↑) (CNOT-X) ⟩
  (X • CNOT) • X ↑
    ≈⟨ by-assoc Eq.refl ⟩
  X • (CNOT • X ↑)
    ≈⟨ back (X) (CNOT-X↑) ⟩
  X • (X • X ↑ • CNOT)
    ≈⟨ by-assoc Eq.refl ⟩
  (X • X) • X ↑ • CNOT
    ≈⟨ front (X ↑ • CNOT) (ax (DX tt)) ⟩
  (ε) • X ↑ • CNOT
    ≈⟨ by-assoc Eq.refl ⟩
  X ↑ • CNOT ∎
  where open Width (₂₊ n)

-- X past a swap.
SWAP-X : (₂₊ n) ⊢ SWAP • X ≈ X ↑ • SWAP
SWAP-X {n} = begin
  SWAP • X
    ≈⟨ by-assoc Eq.refl ⟩
  SWAP • X • (ε)
    ≈⟨ back (SWAP) (back (X) (sym swap-order)) ⟩
  SWAP • X • (SWAP • SWAP)
    ≈⟨ by-assoc Eq.refl ⟩
  SWAP • (X • SWAP) • SWAP
    ≈⟨ back (SWAP) (front (SWAP) swap-X) ⟩
  SWAP • (SWAP • X ↑) • SWAP
    ≈⟨ by-assoc Eq.refl ⟩
  (SWAP • SWAP) • X ↑ • SWAP
    ≈⟨ front (X ↑ • SWAP) swap-order ⟩
  (ε) • X ↑ • SWAP
    ≈⟨ by-assoc Eq.refl ⟩
  X ↑ • SWAP ∎
  where open Width (₂₊ n)

SWAP-X↑ : (₂₊ n) ⊢ SWAP • X ↑ ≈ X • SWAP
SWAP-X↑ {n} = begin
  SWAP • X ↑
    ≈⟨ by-assoc Eq.refl ⟩
  (SWAP • X ↑)
    ≈⟨ sym swap-X ⟩
  (X • SWAP)
    ≈⟨ by-assoc Eq.refl ⟩
  X • SWAP ∎
  where open Width (₂₊ n)

SWAP-XX↑ : (₂₊ n) ⊢ SWAP • X • X ↑ ≈ X • X ↑ • SWAP
SWAP-XX↑ {n} = begin
  SWAP • X • X ↑
    ≈⟨ by-assoc Eq.refl ⟩
  SWAP • (X • X ↑)
    ≈⟨ back (SWAP) (sym (ax' (comm₁ X-gate X-gen))) ⟩
  SWAP • (X ↑ • X)
    ≈⟨ by-assoc Eq.refl ⟩
  (SWAP • X ↑) • X
    ≈⟨ front (X) (sym swap-X) ⟩
  (X • SWAP) • X
    ≈⟨ by-assoc Eq.refl ⟩
  X • (SWAP • X)
    ≈⟨ back (X) (SWAP-X) ⟩
  X • (X ↑ • SWAP)
    ≈⟨ by-assoc Eq.refl ⟩
  X • X ↑ • SWAP ∎
  where open Width (₂₊ n)
