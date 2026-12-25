{-# OPTIONS --safe --without-K #-}

-- Makary, Proposition 6.1. All the equations below are derived in
-- the seven-rule PROP. Indices count letters from zero.
module Typed.Makary.Sym.RealTernary where

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using ([] ; _∷_)
import Relation.Binary.PropositionalEquality as E
open import Notations using (₁₊ ; ₂₊ ; ₃₊)
open import Typed.Makary.Sym.Real
open import Typed.Makary.Sym.RealBinary

private variable n : ℕ

-- The R13 and R15 derivations of Supplement A use neither R16 nor
-- any unrecovered rule. Replay them in diagram order.
R13 : Eqn (₃₊ n)
R13 = derive
  (cz ↥ ∷ cz ∷ [])
  (cz ∷ cz ↥ ∷ [])
  ( rw 1 (sym⁼ (lift⁼ R3))
  ∷ rw 4 (sym⁼ (lift⁼ (lift⁼ R3)))
  ∷ perm (cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ∷ h ↥ ↥ ∷ [])
  ∷ rw 3 (sym⁼ (lift⁼ R5))
  ∷ rw 4 (sym⁼ (lift⁼ R3))
  ∷ rw 6 (sym⁼ (lift⁼ (lift⁼ R3)))
  ∷ perm (cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ∷ cz ∷ h ↥ ↥ ∷ [])
  ∷ rw 6 (sym⁼ (lift⁼ R5))
  ∷ rw 7 (sym⁼ (lift⁼ R3))
  ∷ perm (cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ∷ cz ∷ h ↥ ↥ ∷ [])
  ∷ rw 9 (sym⁼ (lift⁼ (lift⁼ R3)))
  ∷ perm (cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ∷ cz ∷ h ↥ ↥ ∷ [])
  ∷ rw 9 (sym⁼ (lift⁼ R5))
  ∷ rw 10 (sym⁼ (lift⁼ R3))
  ∷ perm (cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ∷ cz ∷ h ↥ ↥ ∷ [])
  ∷ rw 11 (sym⁼ R5)
  ∷ rw 12 (sym⁼ R3)
  ∷ rw 14 (sym⁼ (lift⁼ R3))
  ∷ perm (cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ∷ cz ∷ h ∷ h ↥ ∷ h ∷ h ↥ ∷ cz ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ∷ cz ∷ h ↥ ↥ ∷ [])
  ∷ rw 14 (sym⁼ R5)
  ∷ rw 15 (sym⁼ (lift⁼ R5))
  ∷ perm (cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ∷ cz ∷ h ∷ h ↥ ∷ cz ∷ cz ↥ ∷ cz ↥ ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ cz ∷ h ↥ ↥ ∷ [])
  ∷ rw 16 Rstar
  ∷ rw 27 (lift⁼ R3)
  ∷ rw 26 R5
  ∷ perm (cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ cz ∷ h ∷ h ↥ ∷ cz ∷ cz ↥ ∷ cz ∷ h ↥ ↥ ∷ h ↥ ∷ h ∷ cz ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ [])
  ∷ rw 2 (lift⁼ R12)
  ∷ rw 0 (sym⁼ (lift⁼ R3))
  ∷ rw 2 (sym⁼ (lift⁼ (lift⁼ R3)))
  ∷ perm (h ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ∷ h ∷ h ↥ ∷ cz ∷ cz ↥ ∷ cz ∷ h ↥ ↥ ∷ h ↥ ∷ h ∷ cz ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ [])
  ∷ rw 2 (sym⁼ (lift⁼ R5))
  ∷ perm (h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ∷ h ∷ h ↥ ∷ cz ∷ cz ↥ ∷ cz ∷ h ↥ ↥ ∷ h ↥ ∷ h ∷ cz ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ [])
  ∷ rw 3 (sym⁼ (lift⁼ R3))
  ∷ rw 5 (sym⁼ (lift⁼ (lift⁼ R3)))
  ∷ perm (h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ∷ h ∷ h ↥ ∷ cz ∷ cz ↥ ∷ cz ∷ h ↥ ↥ ∷ h ↥ ∷ h ∷ cz ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ [])
  ∷ rw 5 (sym⁼ (lift⁼ R5))
  ∷ perm (h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ∷ h ∷ h ↥ ∷ cz ∷ cz ↥ ∷ cz ∷ h ↥ ↥ ∷ h ↥ ∷ h ∷ cz ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ [])
  ∷ rw 6 (sym⁼ (lift⁼ R12))
  ∷ perm (h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ∷ h ∷ h ↥ ∷ cz ∷ cz ↥ ∷ cz ∷ h ↥ ↥ ∷ h ↥ ∷ h ∷ cz ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ [])
  ∷ rw 13 (lift⁼ R5)
  ∷ rw 12 (lift⁼ (lift⁼ R3))
  ∷ rw 11 (lift⁼ R3)
  ∷ perm (h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ∷ h ∷ h ↥ ∷ cz ∷ cz ↥ ∷ cz ∷ h ↥ ↥ ∷ h ↥ ∷ h ∷ cz ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ [])
  ∷ rw 10 (lift⁼ R5)
  ∷ rw 9 (lift⁼ (lift⁼ R3))
  ∷ rw 8 (lift⁼ R3)
  ∷ rw 7 (lift⁼ R5)
  ∷ perm (h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ h ↥ ∷ cz ∷ h ∷ h ↥ ∷ cz ∷ cz ↥ ∷ cz ∷ h ↥ ↥ ∷ h ↥ ∷ h ∷ cz ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ [])
  ∷ rw 7 (lift⁼ R3)
  ∷ perm (h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ cz ∷ h ∷ h ↥ ∷ cz ∷ cz ↥ ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ [])
  ∷ rw 16 (sym⁼ (lift⁼ R5))
  ∷ rw 17 (sym⁼ (lift⁼ R3))
  ∷ rw 19 (sym⁼ (lift⁼ (lift⁼ R3)))
  ∷ perm (h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ cz ∷ h ∷ h ↥ ∷ cz ∷ cz ↥ ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ [])
  ∷ rw 19 (sym⁼ (lift⁼ R5))
  ∷ perm (h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ cz ∷ h ∷ h ↥ ∷ cz ∷ cz ↥ ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ [])
  ∷ rw 20 (sym⁼ (lift⁼ R3))
  ∷ rw 21 (sym⁼ (lift⁼ (lift⁼ R3)))
  ∷ rw 22 (sym⁼ (lift⁼ R5))
  ∷ perm (h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ cz ∷ h ∷ h ↥ ∷ cz ∷ cz ↥ ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ [])
  ∷ rw 23 (sym⁼ (lift⁼ R12))
  ∷ perm (h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ cz ∷ h ∷ h ↥ ∷ cz ∷ cz ↥ ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ [])
  ∷ rw 30 (lift⁼ R5)
  ∷ rw 29 (lift⁼ (lift⁼ R3))
  ∷ rw 28 (lift⁼ R3)
  ∷ perm (h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ cz ∷ h ∷ h ↥ ∷ cz ∷ cz ↥ ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ [])
  ∷ rw 27 (lift⁼ R5)
  ∷ perm (h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ cz ∷ h ∷ h ↥ ∷ cz ∷ cz ↥ ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ h ↥ ↥ ∷ [])
  ∷ rw 27 (lift⁼ (lift⁼ R3))
  ∷ rw 25 (lift⁼ R3)
  ∷ rw 24 (sym⁼ (lift⁼ (lift⁼ R3)))
  ∷ perm (h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ cz ∷ h ∷ h ↥ ∷ cz ∷ cz ↥ ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ [])
  ∷ rw 16 (sym⁼ (lift⁼ R12))
  ∷ perm (h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ h ↥ ↥ ∷ cz ↥ ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ [])
  ∷ rw 11 Rstar
  ∷ perm (h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ cz ∷ h ↥ ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ h ∷ cz ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ cz ∷ h ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ [])
  ∷ rw 11 (lift⁼ (lift⁼ R3))
  ∷ perm (h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ cz ∷ h ∷ h ↥ ∷ cz ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ cz ∷ h ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ [])
  ∷ rw 9 R5
  ∷ rw 8 (lift⁼ R3)
  ∷ rw 7 R3
  ∷ perm (h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ cz ∷ cz ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ cz ∷ h ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ [])
  ∷ rw 6 R5
  ∷ rw 5 (lift⁼ R5)
  ∷ rw 4 (lift⁼ (lift⁼ R3))
  ∷ perm (h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ cz ∷ h ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ [])
  ∷ rw 3 (lift⁼ R3)
  ∷ rw 2 (lift⁼ R5)
  ∷ perm (h ↥ ↥ ∷ h ↥ ∷ h ↥ ∷ cz ∷ h ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ [])
  ∷ rw 1 (lift⁼ R3)
  ∷ perm (cz ∷ h ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ [])
  ∷ rw 3 (lift⁼ (lift⁼ R3))
  ∷ rw 1 (lift⁼ R3)
  ∷ []) E.refl

R15 : Eqn (₃₊ n)
R15 = derive
  (cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ∷ [])
  (h ↥ ↥ ∷ cz ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ [])
  ( rw 6 (sym⁼ R3)
  ∷ perm (h ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ h ∷ cz ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ∷ [])
  ∷ rw 6 (sym⁼ R5)
  ∷ perm (h ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ cz ∷ h ↥ ↥ ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ∷ [])
  ∷ rw 4 R13
  ∷ rw 18 (sym⁼ (lift⁼ R3))
  ∷ perm (cz ↥ ∷ h ↥ ∷ h ∷ cz ∷ h ↥ ↥ ∷ cz ↥ ∷ cz ∷ h ↥ ↥ ∷ h ↥ ∷ h ∷ cz ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ cz ∷ h ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ [])
  ∷ rw 6 (sym⁼ Rstar)
  ∷ rw 5 (lift⁼ R5)
  ∷ perm (h ∷ cz ↥ ∷ h ↥ ∷ cz ∷ cz ∷ h ↥ ↥ ∷ h ↥ ∷ h ∷ cz ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ [])
  ∷ rw 3 R5
  ∷ perm (h ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ h ↥ ∷ h ∷ cz ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ [])
  ∷ rw 3 (lift⁼ R3)
  ∷ perm (cz ↥ ∷ h ↥ ↥ ∷ h ∷ h ∷ cz ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ [])
  ∷ rw 2 R3
  ∷ perm (cz ↥ ∷ cz ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ [])
  ∷ rw 3 (lift⁼ R12)
  ∷ rw 10 (lift⁼ (lift⁼ R3))
  ∷ rw 11 (sym⁼ (lift⁼ R5))
  ∷ rw 12 (sym⁼ (lift⁼ R3))
  ∷ rw 14 (sym⁼ (lift⁼ (lift⁼ R3)))
  ∷ perm (cz ↥ ∷ cz ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ [])
  ∷ rw 14 (sym⁼ (lift⁼ R5))
  ∷ rw 15 (sym⁼ (lift⁼ R3))
  ∷ rw 17 (sym⁼ (lift⁼ (lift⁼ R3)))
  ∷ perm (cz ↥ ∷ cz ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ [])
  ∷ rw 17 (sym⁼ (lift⁼ R5))
  ∷ perm (cz ↥ ∷ cz ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ h ↥ ∷ h ↥ ↥ ∷ cz ↥ ∷ [])
  ∷ rw 10 (lift⁼ R12)
  ∷ rw 9 (lift⁼ R5)
  ∷ rw 8 (lift⁼ (lift⁼ R3))
  ∷ rw 7 (lift⁼ R3)
  ∷ rw 6 (lift⁼ R5)
  ∷ rw 5 (lift⁼ (lift⁼ R3))
  ∷ rw 4 (lift⁼ R3)
  ∷ rw 3 (lift⁼ R5)
  ∷ rw 2 (lift⁼ (lift⁼ R3))
  ∷ rw 0 R13
  ∷ rw 1 (lift⁼ R5)
  ∷ perm (h ↥ ↥ ∷ cz ∷ h ↥ ∷ cz ↥ ∷ h ↥ ↥ ∷ h ↥ ∷ cz ↥ ∷ [])
  ∷ []) E.refl

-- Reversing the three wires sends R15 to R16.
reverse² : Eqn (₃₊ n)
reverse² = derive
  (t ∷ t ↥ ∷ t ∷ t ∷ t ↥ ∷ t ∷ [])
  ([])
  ( rw 2 tt₀
  ∷ rw 1 (lift⁼ tt₀)
  ∷ rw 0 tt₀
  ∷ []) E.refl

reverse-CZ : Eqn (₃₊ n)
reverse-CZ = derive
  (cz ∷ t ∷ t ↥ ∷ t ∷ [])
  (t ∷ t ↥ ∷ t ∷ cz ↥ ∷ [])
  ( rw 0 exchange
  ∷ rw 1 ct₃
  ∷ []) E.refl

reverse-CZ′ : Eqn (₃₊ n)
reverse-CZ′ = derive
  (cz ↥ ∷ t ∷ t ↥ ∷ t ∷ [])
  (t ∷ t ↥ ∷ t ∷ cz ∷ [])
  ( rw 0 (sym⁼ reverse²)
  ∷ rw 3 (sym⁼ reverse-CZ)
  ∷ rw 4 reverse²
  ∷ []) E.refl

reverse-H : Eqn (₃₊ n)
reverse-H = derive
  (h ∷ t ∷ t ↥ ∷ t ∷ [])
  (t ∷ t ↥ ∷ t ∷ h ↥ ↥ ∷ [])
  ( rw 0 ht
  ∷ rw 1 (lift⁼ ht)
  ∷ perm (t ∷ t ↥ ∷ t ∷ h ↥ ↥ ∷ [])
  ∷ []) E.refl

reverse-H′ : Eqn (₃₊ n)
reverse-H′ = derive
  (h ↥ ↥ ∷ t ∷ t ↥ ∷ t ∷ [])
  (t ∷ t ↥ ∷ t ∷ h ∷ [])
  ( perm (t ∷ h ↥ ↥ ∷ t ↥ ∷ t ∷ [])
  ∷ rw 1 (lift⁼ Ht)
  ∷ rw 2 Ht
  ∷ []) E.refl

reverse-middle : Eqn (₃₊ n)
reverse-middle = derive
  (h ↥ ∷ t ∷ t ↥ ∷ t ∷ [])
  (t ∷ t ↥ ∷ t ∷ h ↥ ∷ [])
  ( rw 0 Ht
  ∷ perm (t ∷ t ↥ ∷ h ∷ t ∷ [])
  ∷ rw 2 ht
  ∷ []) E.refl

R16 : Eqn (₃₊ n)
R16 = derive
  (cz ∷ h ↥ ∷ h ∷ cz ∷ h ↥ ∷ h ∷ cz ↥ ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ h ↥ ∷ h ∷ cz ↥ ∷ [])
  (cz ↥ ∷ h ∷ h ↥ ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ [])
  ( perm (cz ∷ h ∷ h ↥ ∷ cz ∷ h ∷ h ↥ ∷ cz ↥ ∷ cz ∷ h ∷ h ↥ ∷ cz ∷ h ∷ h ↥ ∷ cz ↥ ∷ [])
  ∷ rw 14 (sym⁼ reverse²)
  ∷ rw 13 reverse-CZ′
  ∷ rw 12 reverse-middle
  ∷ rw 11 reverse-H
  ∷ rw 10 reverse-CZ
  ∷ rw 9 reverse-middle
  ∷ rw 8 reverse-H
  ∷ rw 7 reverse-CZ
  ∷ rw 6 reverse-CZ′
  ∷ rw 5 reverse-middle
  ∷ rw 4 reverse-H
  ∷ rw 3 reverse-CZ
  ∷ rw 2 reverse-middle
  ∷ rw 1 reverse-H
  ∷ rw 0 reverse-CZ
  ∷ rw 3 R15
  ∷ rw 0 (sym⁼ reverse-H)
  ∷ rw 1 (sym⁼ reverse-CZ′)
  ∷ rw 2 (sym⁼ reverse-middle)
  ∷ rw 3 (sym⁼ reverse-CZ)
  ∷ rw 4 (sym⁼ reverse-H)
  ∷ rw 5 (sym⁼ reverse-middle)
  ∷ rw 6 (sym⁼ reverse-CZ)
  ∷ rw 7 reverse²
  ∷ perm (cz ↥ ∷ h ∷ h ↥ ∷ cz ∷ h ↥ ∷ h ∷ cz ∷ [])
  ∷ []) E.refl
