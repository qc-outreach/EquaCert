{-# OPTIONS --safe --without-K #-}

-- Proof certificates reconstructed from Supplement A of Makary, arXiv:2612.04550.
-- Each index counts letters in the current word, starting at zero.
module Typed.Makary.RealDeductions where

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (_∷_ ; [])
import Relation.Binary.PropositionalEquality as E
open import Word.Base using (ε ; _•_)
open import Notations using (₁₊ ; ₂₊ ; ₃₊)
import Presentation.Base as P
open import Typed.Makary.Real

private variable n : ℕ

R6-proof : (₂₊ n) ⊢ CZ • Z ↑ ≈ Z ↑ • CZ
R6-proof = prove
  (CZ • Z ↑)
  (Z ↑ • CZ)
  ( at 1 (rev R3)
  ∷ at 2 swap-h-z1
  ∷ at 3 (rev R5)
  ∷ at 4 (rev R3)
  ∷ at 5 (rev R5)
  ∷ at 1 swap-h-z1
  ∷ at 1 (rev R11)
  ∷ at 0 R5
  ∷ at 1 R11
  ∷ at 5 R5
  ∷ at 1 swap-z1-h
  ∷ at 0 R3
  ∷ at 2 R3
  ∷ []) E.refl

R6 : Law (₂₊ n)
R6 = pack R6-proof

R7-proof : (₂₊ n) ⊢ CZ • Z ≈ Z • CZ
R7-proof = prove
  (CZ • Z)
  (Z • CZ)
  ( at 1 (rev (rise R3))
  ∷ at 4 (rev R5)
  ∷ at 5 (rev (rise R3))
  ∷ at 6 (rev R5)
  ∷ at 2 swap-h1-z
  ∷ at 2 (rev R10)
  ∷ at 0 R10
  ∷ at 4 R5
  ∷ at 3 (rise R3)
  ∷ at 2 R5
  ∷ at 1 (rise R3)
  ∷ []) E.refl

R7 : Law (₂₊ n)
R7 = pack R7-proof

R8-part1 : (₂₊ n) ⊢ CZ • H ↑ • Z ↑ • H ↑ ≈ H ↑ • Z ↑ • CZ • H • H ↑ • H • CZ • H • H ↑ • CZ • H • CZ • H • H ↑ • H ↑ • CZ • H • Z ↑ • H ↑
R8-part1 = prove
  (CZ • H ↑ • Z ↑ • H ↑)
  (H ↑ • Z ↑ • CZ • H • H ↑ • H • CZ • H • H ↑ • CZ • H • CZ • H • H ↑ • H ↑ • CZ • H • Z ↑ • H ↑)
  ( at 1 (rev R3)
  ∷ at 2 swap-h-h1
  ∷ at 3 (rev R5)
  ∷ at 4 (rev (rise R3))
  ∷ at 5 (rev R5)
  ∷ at 6 (rev R3)
  ∷ at 6 (rev (rise R3))
  ∷ at 7 swap-h1-h
  ∷ at 8 swap-h1-h
  ∷ at 8 (rev R5)
  ∷ at 9 (rev R3)
  ∷ at 9 (rev (rise R3))
  ∷ at 10 swap-h1-h
  ∷ at 11 swap-h1-h
  ∷ at 14 swap-h-h1
  ∷ at 11 (rev R5)
  ∷ at 6 swap-h1-h
  ∷ at 9 swap-h1-h
  ∷ at 4 (rev R12)
  ∷ at 3 R5
  ∷ at 2 swap-h1-h
  ∷ at 1 R3
  ∷ at 4 swap-h-h1
  ∷ at 1 (rise R3)
  ∷ at 0 R5
  ∷ at 8 swap-h1-h
  ∷ at 2 R11
  ∷ at 2 swap-z1-h
  ∷ at 1 R3
  ∷ at 10 (rev R3)
  ∷ at 12 (rev (rise R3))
  ∷ at 11 swap-h-h1
  ∷ at 12 swap-h-h1
  ∷ at 12 (rev R5)
  ∷ at 14 swap-h1-h
  ∷ at 5 (rev R12)
  ∷ at 6 swap-h-h1
  ∷ at 4 R5
  ∷ []) E.refl

R8-part2 : (₂₊ n) ⊢ H ↑ • Z ↑ • CZ • H • H ↑ • H • CZ • H • H ↑ • CZ • H • CZ • H • H ↑ • H ↑ • CZ • H • Z ↑ • H ↑ ≈ H ↑ • Z ↑ • Z • H ↑ • CZ
R8-part2 = prove
  (H ↑ • Z ↑ • CZ • H • H ↑ • H • CZ • H • H ↑ • CZ • H • CZ • H • H ↑ • H ↑ • CZ • H • Z ↑ • H ↑)
  (H ↑ • Z ↑ • Z • H ↑ • CZ)
  ( at 4 swap-h1-h
  ∷ at 3 R3
  ∷ at 11 (rise R3)
  ∷ at 7 R11
  ∷ at 13 swap-h-z1
  ∷ at 14 swap-h-h1
  ∷ at 11 R5
  ∷ at 12 swap-h1-h
  ∷ at 11 swap-z1-h
  ∷ at 10 R3
  ∷ at 7 swap-z1-h
  ∷ at 6 swap-h1-h
  ∷ at 5 R3
  ∷ at 6 (rev R6)
  ∷ at 2 R10
  ∷ at 6 R5
  ∷ at 6 (rise R2)
  ∷ at 5 (rise R3)
  ∷ []) E.refl

R8-proof : (₂₊ n) ⊢ CZ • H ↑ • Z ↑ • H ↑ ≈ H ↑ • Z ↑ • Z • H ↑ • CZ
R8-proof = (P.trans R8-part1 R8-part2)

R8 : Law (₂₊ n)
R8 = pack R8-proof

R9-part1 : (₂₊ n) ⊢ CZ • H • Z • H ≈ H ↑ • H • CZ • H ↑ • H ↑ • H • CZ • H • H ↑ • CZ • H • CZ • Z • H ↑ • CZ • Z • H
R9-part1 = prove
  (CZ • H • Z • H)
  (H ↑ • H • CZ • H ↑ • H ↑ • H • CZ • H • H ↑ • CZ • H • CZ • Z • H ↑ • CZ • Z • H)
  ( at 1 (rev (rise R3))
  ∷ at 1 (rev R3)
  ∷ at 2 swap-h-h1
  ∷ at 4 swap-h1-h
  ∷ at 3 (rev R5)
  ∷ at 6 swap-h-h1
  ∷ at 4 (rev (rise R3))
  ∷ at 7 swap-h-h1
  ∷ at 5 (rev R5)
  ∷ at 6 (rev R3)
  ∷ at 6 (rev (rise R3))
  ∷ at 7 swap-h1-h
  ∷ at 8 swap-h1-h
  ∷ at 8 (rev R5)
  ∷ at 9 (rev R3)
  ∷ at 9 (rev (rise R3))
  ∷ at 10 swap-h1-h
  ∷ at 11 swap-h1-h
  ∷ at 14 swap-h-h1
  ∷ at 19 swap-h1-h
  ∷ at 11 (rev R5)
  ∷ at 6 swap-h1-h
  ∷ at 9 swap-h1-h
  ∷ at 4 (rev R12)
  ∷ at 3 R5
  ∷ at 2 swap-h1-h
  ∷ at 1 R3
  ∷ at 4 swap-h-h1
  ∷ at 1 (rise R3)
  ∷ at 0 R5
  ∷ at 14 swap-h1-h
  ∷ at 13 R3
  ∷ at 8 swap-h1-h
  ∷ at 9 (rev R5)
  ∷ at 10 R10
  ∷ at 14 R5
  ∷ at 13 (rise R3)
  ∷ at 3 (rev (rise R3))
  ∷ []) E.refl

R9-part2 : (₂₊ n) ⊢ H ↑ • H • CZ • H ↑ • H ↑ • H • CZ • H • H ↑ • CZ • H • CZ • Z • H ↑ • CZ • Z • H ≈ H • Z • Z ↑ • H • CZ
R9-part2 = prove
  (H ↑ • H • CZ • H ↑ • H ↑ • H • CZ • H • H ↑ • CZ • H • CZ • Z • H ↑ • CZ • Z • H)
  (H • Z • Z ↑ • H • CZ)
  ( at 4 swap-h1-h
  ∷ at 3 (rev R3)
  ∷ at 6 swap-h-h1
  ∷ at 6 (rev R5)
  ∷ at 8 swap-h1-h
  ∷ at 16 swap-z-h1
  ∷ at 7 R12
  ∷ at 14 R5
  ∷ at 13 (rise R3)
  ∷ at 9 swap-h-h1
  ∷ at 3 R3
  ∷ at 0 swap-h1-h
  ∷ at 1 (rev R5)
  ∷ at 2 R10
  ∷ at 6 R5
  ∷ at 5 (rise R3)
  ∷ at 6 swap-h1-h
  ∷ at 4 R5
  ∷ at 4 swap-h-h1
  ∷ at 3 (rise R3)
  ∷ at 1 R7
  ∷ at 6 (rev R7)
  ∷ at 2 R11
  ∷ at 6 R5
  ∷ at 6 R2
  ∷ at 5 R3
  ∷ []) E.refl

R9-proof : (₂₊ n) ⊢ CZ • H • Z • H ≈ H • Z • Z ↑ • H • CZ
R9-proof = (P.trans R9-part1 R9-part2)

R9 : Law (₂₊ n)
R9 = pack R9-proof

R13-part1 : (₃₊ n) ⊢ CZ • CZ ↑ ≈ H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H • H ↑ • H ↑ ↑ • CZ • CZ ↑ • CZ • H ↑ • H • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑
R13-part1 = prove
  (CZ • CZ ↑)
  (H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H • H ↑ • H ↑ ↑ • CZ • CZ ↑ • CZ • H ↑ • H • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑)
  ( at 1 (rev (rise R3))
  ∷ at 0 (rev (rise (rise R3)))
  ∷ at 1 swap-h2-c
  ∷ at 2 swap-h2-h1
  ∷ at 3 (rev (rise R5))
  ∷ at 4 (rev (rise R3))
  ∷ at 4 (rev (rise (rise R3)))
  ∷ at 5 swap-h2-h1
  ∷ at 6 (rev (rise R5))
  ∷ at 7 (rev (rise R3))
  ∷ at 10 swap-h2-h1
  ∷ at 7 (rev (rise (rise R3)))
  ∷ at 8 swap-h2-h1
  ∷ at 12 swap-h1-h2
  ∷ at 9 (rev (rise R5))
  ∷ at 10 (rev (rise R3))
  ∷ at 19 swap-h2-h1
  ∷ at 11 (rev R5)
  ∷ at 12 (rev R3)
  ∷ at 12 (rev (rise R3))
  ∷ at 13 swap-h1-h
  ∷ at 14 (rev R5)
  ∷ at 15 (rev (rise R5))
  ∷ at 4 swap-h2-h1
  ∷ at 7 swap-h2-h1
  ∷ at 12 swap-h1-h
  ∷ at 3 Rstar
  ∷ at 2 (rise R3)
  ∷ at 1 R5
  ∷ at 18 swap-h2-h1
  ∷ at 21 swap-h2-h1
  ∷ at 17 (rise R12)
  ∷ at 27 (rev (rise R3))
  ∷ at 27 (rev (rise (rise R3)))
  ∷ at 28 swap-h2-h1
  ∷ at 29 (rev (rise R5))
  ∷ at 31 swap-h2-h1
  ∷ at 30 (rev (rise R3))
  ∷ []) E.refl

R13-part2 : (₃₊ n) ⊢ H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H • H ↑ • H ↑ ↑ • CZ • CZ ↑ • CZ • H ↑ • H • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ ≈ H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H • H ↑ • CZ • CZ ↑ • CZ • H ↑ • H • CZ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑
R13-part2 = prove
  (H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H • H ↑ • H ↑ ↑ • CZ • CZ ↑ • CZ • H ↑ • H • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑)
  (H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H • H ↑ • CZ • CZ ↑ • CZ • H ↑ • H • CZ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑)
  ( at 30 (rev (rise (rise R3)))
  ∷ at 31 swap-h2-h1
  ∷ at 32 (rev (rise R5))
  ∷ at 27 swap-h2-h1
  ∷ at 30 swap-h2-h1
  ∷ at 34 swap-h2-h1
  ∷ at 25 (rev (rise R12))
  ∷ at 26 swap-h1-h2
  ∷ at 24 (rise R5)
  ∷ at 23 (rise (rise R3))
  ∷ at 22 (rise R3)
  ∷ at 23 swap-h1-h2
  ∷ at 21 (rise R5)
  ∷ at 20 (rise (rise R3))
  ∷ at 19 (rise R3)
  ∷ at 18 (rise R5)
  ∷ at 17 swap-h2-h1
  ∷ at 16 (rise R3)
  ∷ at 8 swap-h1-h2
  ∷ at 7 swap-h-h2
  ∷ at 6 swap-c-h2
  ∷ at 7 (rev (rise R5))
  ∷ at 8 (rev (rise R3))
  ∷ at 8 (rev (rise (rise R3)))
  ∷ at 9 swap-h2-h1
  ∷ at 10 (rev (rise R5))
  ∷ at 12 swap-h2-h1
  ∷ at 11 (rev (rise R3))
  ∷ at 12 (rev (rise (rise R3)))
  ∷ at 13 (rev (rise R5))
  ∷ at 8 swap-h2-h1
  ∷ at 15 swap-h2-h1
  ∷ at 18 swap-h1-h2
  ∷ at 6 (rev (rise R12))
  ∷ at 7 swap-h1-h2
  ∷ at 18 swap-h2-h1
  ∷ at 5 (rise R5)
  ∷ at 4 (rise (rise R3))
  ∷ []) E.refl

R13-part3 : (₃₊ n) ⊢ H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H • H ↑ • CZ • CZ ↑ • CZ • H ↑ • H • CZ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ ≈ CZ ↑ • CZ
R13-part3 = prove
  (H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H • H ↑ • CZ • CZ ↑ • CZ • H ↑ • H • CZ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑)
  (CZ ↑ • CZ)
  ( at 3 (rise R3)
  ∷ at 4 swap-h1-h2
  ∷ at 2 (rise R5)
  ∷ at 1 swap-h1-h2
  ∷ at 0 (rise (rise R3))
  ∷ at 0 (rise R3)
  ∷ at 1 (rev (rise (rise R3)))
  ∷ at 2 swap-h2-h1
  ∷ at 3 (rev (rise R12))
  ∷ at 19 swap-c-h2
  ∷ at 18 swap-h-h2
  ∷ at 17 swap-h1-h2
  ∷ at 16 swap-c-h2
  ∷ at 18 swap-h1-h
  ∷ at 3 Rstar
  ∷ at 14 swap-c-h2
  ∷ at 13 (rise (rise R3))
  ∷ at 15 swap-h-h1
  ∷ at 13 R5
  ∷ at 12 (rise R3)
  ∷ at 11 R3
  ∷ at 13 swap-h1-h2
  ∷ at 10 R5
  ∷ at 9 (rise R5)
  ∷ at 8 (rise (rise R3))
  ∷ at 10 swap-h1-h2
  ∷ at 7 (rise R3)
  ∷ at 6 (rise R5)
  ∷ at 6 swap-h2-h1
  ∷ at 5 (rise R3)
  ∷ at 4 swap-c-h2
  ∷ at 3 swap-h1-h2
  ∷ at 2 swap-h1-h2
  ∷ at 1 (rise (rise R3))
  ∷ at 1 (rise R3)
  ∷ []) E.refl

R13-proof : (₃₊ n) ⊢ CZ • CZ ↑ ≈ CZ ↑ • CZ
R13-proof = (P.trans R13-part1 (P.trans R13-part2 R13-part3))

R13 : Law (₃₊ n)
R13 = pack R13-proof

R14-part1 : (₃₊ n) ⊢ H • CZ • H • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ • CZ • H • H ↑ • CZ • H ≈ H • CZ • H • H ↑ • CZ • CZ • H • H ↑ • CZ • H • CZ ↑ • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • CZ • H • H ↑ • CZ • H ↑
R14-part1 = prove
  (H • CZ • H • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ • CZ • H • H ↑ • CZ • H)
  (H • CZ • H • H ↑ • CZ • CZ • H • H ↑ • CZ • H • CZ ↑ • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • CZ • H • H ↑ • CZ • H ↑)
  ( at 5 (rev R3)
  ∷ at 6 swap-h-h1
  ∷ at 7 swap-h-c1
  ∷ at 8 swap-h-h1
  ∷ at 9 (rev R5)
  ∷ at 10 (rev R3)
  ∷ at 10 (rev (rise R3))
  ∷ at 11 swap-h1-h
  ∷ at 12 swap-h1-h
  ∷ at 17 swap-h-h1
  ∷ at 12 (rev R5)
  ∷ at 13 (rev R3)
  ∷ at 14 (rev (rise R3))
  ∷ at 15 swap-h1-h
  ∷ at 23 swap-h1-h
  ∷ at 15 (rev R5)
  ∷ at 16 R12
  ∷ at 23 R5
  ∷ at 23 swap-h-h1
  ∷ at 22 (rise R3)
  ∷ at 21 R3
  ∷ at 20 R5
  ∷ at 19 swap-h1-h
  ∷ at 18 R3
  ∷ at 10 swap-h1-h
  ∷ at 8 (rev R12)
  ∷ at 14 (rev (rise R5))
  ∷ at 12 swap-h-h1
  ∷ at 8 (rev R16)
  ∷ at 8 swap-c1-h
  ∷ at 7 swap-c1-h
  ∷ at 6 swap-h1-h
  ∷ at 5 R3
  ∷ at 10 swap-h-h1
  ∷ at 6 (rise R5)
  ∷ at 8 swap-h1-h
  ∷ at 11 swap-c1-h
  ∷ at 5 (rise R3)
  ∷ []) E.refl

R14-part2 : (₃₊ n) ⊢ H • CZ • H • H ↑ • CZ • CZ • H • H ↑ • CZ • H • CZ ↑ • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • CZ • H • H ↑ • CZ • H ↑ ≈ H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑
R14-part2 = prove
  (H • CZ • H • H ↑ • CZ • CZ • H • H ↑ • CZ • H • CZ ↑ • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • CZ • H • H ↑ • CZ • H ↑)
  (H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑)
  ( at 4 R5
  ∷ at 4 swap-h-h1
  ∷ at 3 (rise R3)
  ∷ at 2 R3
  ∷ at 1 R5
  ∷ at 0 R3
  ∷ at 0 (rev (rise (rise R3)))
  ∷ at 3 (rev (rise (rise R3)))
  ∷ at 4 swap-h2-h1
  ∷ at 5 (rev (rise R5))
  ∷ at 6 (rev (rise R3))
  ∷ at 6 (rev (rise (rise R3)))
  ∷ at 7 swap-h2-h1
  ∷ at 8 (rev (rise R5))
  ∷ at 3 swap-h2-h1
  ∷ at 6 swap-h2-h1
  ∷ at 1 (rev (rise R12))
  ∷ at 10 swap-h2-h1
  ∷ at 8 (rev R5)
  ∷ at 9 (rev (rise R3))
  ∷ at 17 swap-h2-c
  ∷ at 18 swap-h2-h
  ∷ at 19 swap-h2-h1
  ∷ at 24 swap-h-h1
  ∷ at 10 (rev Rstar)
  ∷ at 22 (rise R5)
  ∷ at 21 R5
  ∷ at 20 (rise R3)
  ∷ at 19 R3
  ∷ at 18 R5
  ∷ at 17 (rise R3)
  ∷ at 9 (rev (rise R5))
  ∷ at 10 (rev (rise R3))
  ∷ at 10 (rev (rise (rise R3)))
  ∷ at 11 swap-h2-h1
  ∷ at 17 swap-h1-h2
  ∷ at 12 (rev (rise R5))
  ∷ at 14 swap-h2-h1
  ∷ []) E.refl

R14-part3 : (₃₊ n) ⊢ H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ ≈ H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑
R14-part3 = prove
  (H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑)
  (H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑)
  ( at 22 swap-h1-h2
  ∷ at 13 (rev (rise R3))
  ∷ at 24 swap-h2-h1
  ∷ at 15 (rev (rise (rise R3)))
  ∷ at 14 swap-h1-h2
  ∷ at 15 swap-h1-h2
  ∷ at 23 swap-h2-h1
  ∷ at 15 (rev (rise R5))
  ∷ at 17 swap-h2-h1
  ∷ at 16 (rise R12)
  ∷ at 25 swap-h1-h2
  ∷ at 23 (rise R5)
  ∷ at 22 (rise (rise R3))
  ∷ at 21 (rise R3)
  ∷ at 22 swap-h1-h2
  ∷ at 20 (rise R5)
  ∷ at 19 (rise (rise R3))
  ∷ at 18 (rise R3)
  ∷ at 17 (rise R5)
  ∷ at 10 swap-h2-h1
  ∷ at 7 (rev R13)
  ∷ at 10 swap-h1-h2
  ∷ at 8 (rise R5)
  ∷ at 7 swap-c-h2
  ∷ at 6 (rise (rise R3))
  ∷ []) E.refl

R14-proof : (₃₊ n) ⊢ H • CZ • H • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ • CZ • H • H ↑ • CZ • H ≈ H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑
R14-proof = (P.trans R14-part1 (P.trans R14-part2 R14-part3))

R14 : Law (₃₊ n)
R14 = pack R14-proof

R15-part1 : (₃₊ n) ⊢ CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ ≈ CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ • CZ ↑
R15-part1 = prove
  (CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑)
  (CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ • CZ ↑)
  ( at 8 (rev R3)
  ∷ at 9 swap-h-h1
  ∷ at 10 swap-h-h2
  ∷ at 11 swap-h-c1
  ∷ at 12 swap-h-h1
  ∷ at 13 swap-h-h2
  ∷ at 14 swap-h-c1
  ∷ at 10 (rev R5)
  ∷ at 11 swap-c-h2
  ∷ at 12 R13
  ∷ at 0 (rev (rise R3))
  ∷ at 3 swap-h1-h2
  ∷ at 2 swap-c-h2
  ∷ at 1 swap-h1-h2
  ∷ at 12 swap-c-h2
  ∷ at 16 swap-h1-h2
  ∷ at 15 swap-c-h2
  ∷ at 18 swap-c1-h
  ∷ at 17 swap-h1-h
  ∷ at 2 (rev Rstar)
  ∷ at 14 (rise R5)
  ∷ at 13 swap-c-h2
  ∷ at 16 swap-h-h1
  ∷ at 17 swap-h-c1
  ∷ at 14 R5
  ∷ at 13 swap-h2-h1
  ∷ at 12 (rise R3)
  ∷ at 13 swap-c1-h
  ∷ at 12 swap-h2-h
  ∷ at 11 R3
  ∷ at 10 swap-c-h2
  ∷ at 2 (rise R12)
  ∷ at 1 (rise (rise R3))
  ∷ at 0 (rev (rise R5))
  ∷ at 1 (rev (rise R3))
  ∷ at 1 (rev (rise (rise R3)))
  ∷ at 2 swap-h2-h1
  ∷ at 3 (rev (rise R5))
  ∷ []) E.refl

R15-part2 : (₃₊ n) ⊢ CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ • CZ ↑ ≈ CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ • H ↑ ↑
R15-part2 = prove
  (CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ • CZ ↑)
  (CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ • H ↑ ↑)
  ( at 4 (rev (rise R3))
  ∷ at 4 (rev (rise (rise R3)))
  ∷ at 5 swap-h2-h1
  ∷ at 6 (rev (rise R5))
  ∷ at 8 swap-h2-h1
  ∷ at 11 swap-h2-h1
  ∷ at 16 swap-h1-h2
  ∷ at 19 swap-h1-h2
  ∷ at 7 (rise R12)
  ∷ at 14 (rise R5)
  ∷ at 13 (rise (rise R3))
  ∷ at 12 (rise R3)
  ∷ at 11 (rise R5)
  ∷ at 10 (rise (rise R3))
  ∷ at 9 (rise R3)
  ∷ at 8 (rise R5)
  ∷ at 7 (rise (rise R3))
  ∷ at 7 R13
  ∷ at 6 (rise R5)
  ∷ at 1 swap-h2-h1
  ∷ at 4 swap-h2-h1
  ∷ at 5 swap-h2-c
  ∷ []) E.refl

R15-proof : (₃₊ n) ⊢ CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ ≈ CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ • H ↑ ↑
R15-proof = (P.trans R15-part1 R15-part2)

R15 : Law (₃₊ n)
R15 = pack R15-proof
