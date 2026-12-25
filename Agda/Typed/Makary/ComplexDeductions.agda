{-# OPTIONS --safe --without-K #-}

-- Proof certificates reconstructed from Supplement A of Makary, arXiv:2612.04550.
-- Each index counts letters in the current word, starting at zero.
module Typed.Makary.ComplexDeductions where

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (_∷_ ; [])
import Relation.Binary.PropositionalEquality as E
open import Word.Base using (ε ; _•_)
open import Notations using (₁₊ ; ₂₊ ; ₃₊)
import Presentation.Base as P
open import Typed.Makary.Complex

private variable n : ℕ

U-proof : (₁₊ n) ⊢ H • S • H ≈ ω • S • S • S • H • S • S • S
U-proof = prove
  (H • S • H)
  (ω • S • S • S • H • S • S • S)
  ( at 0 (rev C3)
  ∷ at 3 (rev C2)
  ∷ at 9 (rev C3)
  ∷ at 4 C4
  ∷ at 0 (central 1 (S • S • S • H))
  ∷ []) E.refl

U : Law (₁₊ n)
U = pack U-proof

V-proof : (₁₊ n) ⊢ S • H • S ≈ ω • H • S • S • S • H
V-proof = prove
  (S • H • S)
  (ω • H • S • S • S • H)
  ( at 0 (rev C2)
  ∷ at 1 U
  ∷ at 0 (central 1 (H))
  ∷ at 6 C3
  ∷ []) E.refl

V : Law (₁₊ n)
V = pack V-proof

C6-part1 : (₂₊ n) ⊢ CZ • S ↑ ≈ ω • ω • ω • ω • ω • S • H • S ↑ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • CZ • S • S • S • S ↑ • S • H • H ↑ • S ↑ • H ↑ • S ↑ • S • S ↑ • H ↑ • S ↑ • CZ • H • S ↑
C6-part1 = prove
  (CZ • S ↑)
  (ω • ω • ω • ω • ω • S • H • S ↑ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • CZ • S • S • S • S ↑ • S • H • H ↑ • S ↑ • H ↑ • S ↑ • S • S ↑ • H ↑ • S ↑ • CZ • H • S ↑)
  ( at 1 (rev C2)
  ∷ at 2 (rev C5)
  ∷ at 0 C11
  ∷ at 12 (rev (rise C2))
  ∷ at 13 swap-h1-h
  ∷ at 14 swap-h1-s
  ∷ at 13 (rev (rise C3))
  ∷ at 6 (rev (central 1 (S • H • S • S ↑)))
  ∷ at 10 (rev (rise C4))
  ∷ at 0 (rev C1)
  ∷ at 16 swap-s-s1
  ∷ at 17 swap-s-h1
  ∷ at 18 swap-s-s1
  ∷ at 19 swap-s-h1
  ∷ at 20 swap-s-s1
  ∷ at 21 swap-s-h1
  ∷ at 29 swap-s1-h
  ∷ at 28 swap-s1-h
  ∷ at 27 swap-s1-h
  ∷ at 30 swap-s1-s
  ∷ at 29 swap-s1-s
  ∷ at 28 swap-s1-s
  ∷ at 34 swap-h-s1
  ∷ at 7 (rev (central 7 (S • H • S ↑ • H ↑ • S ↑ • H ↑)))
  ∷ at 13 (rev C10)
  ∷ at 17 swap-s-s1
  ∷ at 18 swap-s-s1
  ∷ at 16 (rev C3)
  ∷ at 22 swap-s1-s
  ∷ at 27 swap-s1-h
  ∷ at 6 (rev (central 1 (S • H • S ↑ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • CZ • S • S • S • S • H • S ↑)))
  ∷ at 21 (rev (rise C4))
  ∷ at 26 swap-s1-s
  ∷ at 25 swap-h1-s
  ∷ at 5 (rev (central 1 (S • H • S ↑ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • CZ • S • S • S • S • H • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • S)))
  ∷ at 25 (rev (rise V))
  ∷ at 18 swap-h-s1
  ∷ at 17 swap-s-s1
  ∷ []) E.refl

C6-part2 : (₂₊ n) ⊢ ω • ω • ω • ω • ω • S • H • S ↑ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • CZ • S • S • S • S ↑ • S • H • H ↑ • S ↑ • H ↑ • S ↑ • S • S ↑ • H ↑ • S ↑ • CZ • H • S ↑ ≈ ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • S • H • S ↑ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • CZ • S ↑ • H ↑ • S • S ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ • S ↑ • H ↑ • S • S ↑ • S • S • H • S • CZ • H • S ↑
C6-part2 = prove
  (ω • ω • ω • ω • ω • S • H • S ↑ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • CZ • S • S • S • S ↑ • S • H • H ↑ • S ↑ • H ↑ • S ↑ • S • S ↑ • H ↑ • S ↑ • CZ • H • S ↑)
  (ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • S • H • S ↑ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • CZ • S ↑ • H ↑ • S • S ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ • S ↑ • H ↑ • S • S ↑ • S • S • H • S • CZ • H • S ↑)
  ( at 16 swap-s-s1
  ∷ at 15 swap-s-s1
  ∷ at 19 swap-h-h1
  ∷ at 18 swap-s-h1
  ∷ at 17 swap-s-h1
  ∷ at 16 swap-s-h1
  ∷ at 20 swap-h-s1
  ∷ at 19 swap-s-s1
  ∷ at 18 swap-s-s1
  ∷ at 17 swap-s-s1
  ∷ at 21 swap-h-h1
  ∷ at 20 swap-s-h1
  ∷ at 19 swap-s-h1
  ∷ at 22 swap-h-s1
  ∷ at 21 swap-s-s1
  ∷ at 20 swap-s-s1
  ∷ at 24 swap-s-s1
  ∷ at 25 swap-s-h1
  ∷ at 26 swap-s-s1
  ∷ at 18 (rev C5)
  ∷ at 20 swap-s-h1
  ∷ at 25 swap-h-s1
  ∷ at 24 swap-s-s1
  ∷ at 23 swap-s-s1
  ∷ at 26 swap-h-h1
  ∷ at 25 swap-s-h1
  ∷ at 27 swap-h-s1
  ∷ at 26 swap-s-s1
  ∷ at 19 (rev (rise C2))
  ∷ at 26 swap-s-h1
  ∷ at 20 (rev (rise C3))
  ∷ at 0 (rev C1)
  ∷ at 22 swap-s-s1
  ∷ at 23 swap-s-h1
  ∷ at 35 swap-s-s1
  ∷ at 36 swap-s-s1
  ∷ at 37 swap-s-h1
  ∷ at 39 swap-s-s1
  ∷ []) E.refl

C6-part3 : (₂₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • S • H • S ↑ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • CZ • S ↑ • H ↑ • S • S ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ • S ↑ • H ↑ • S • S ↑ • S • S • H • S • CZ • H • S ↑ ≈ ω • ω • ω • ω • ω • ω • ω • H ↑ • S • H • S ↑ • S ↑ • H ↑ • CZ • S • S • S • H • CZ • CZ • H ↑ • S ↑ • S ↑ • S • H ↑ • S ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • H • S ↑
C6-part3 = prove
  (ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • S • H • S ↑ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • CZ • S ↑ • H ↑ • S • S ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ • S ↑ • H ↑ • S • S ↑ • S • S • H • S • CZ • H • S ↑)
  (ω • ω • ω • ω • ω • ω • ω • H ↑ • S • H • S ↑ • S ↑ • H ↑ • CZ • S • S • S • H • CZ • CZ • H ↑ • S ↑ • S ↑ • S • H ↑ • S ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • H • S ↑)
  ( at 6 (rev (central 7 (S • H • S ↑ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • CZ)))
  ∷ at 15 (rev C10)
  ∷ at 14 C5
  ∷ at 13 (rise C2)
  ∷ at 12 C5
  ∷ at 6 (rev (rise C2))
  ∷ at 7 swap-h1-s
  ∷ at 8 swap-h1-h
  ∷ at 9 (rise C4)
  ∷ at 6 (central 1 (H ↑ • S • H))
  ∷ at 25 (rev (rise C2))
  ∷ at 26 (rev (rise C3))
  ∷ at 17 swap-h1-s
  ∷ at 16 swap-s1-s
  ∷ at 15 swap-s1-s
  ∷ at 14 swap-h1-s
  ∷ at 19 swap-s1-s
  ∷ at 18 swap-h1-s
  ∷ at 17 swap-s1-s
  ∷ at 16 swap-s1-s
  ∷ at 15 swap-h1-s
  ∷ at 20 swap-s1-s
  ∷ at 19 swap-h1-s
  ∷ at 18 swap-s1-s
  ∷ at 17 swap-s1-s
  ∷ at 16 swap-h1-s
  ∷ at 21 swap-s1-h
  ∷ at 20 swap-h1-h
  ∷ at 19 swap-s1-h
  ∷ at 18 swap-s1-h
  ∷ at 17 swap-h1-h
  ∷ at 22 swap-s1-s
  ∷ at 21 swap-h1-s
  ∷ at 20 swap-s1-s
  ∷ at 19 swap-s1-s
  ∷ at 18 (rev C5)
  ∷ at 21 swap-s-s1
  ∷ at 22 swap-s-s1
  ∷ []) E.refl

C6-part4 : (₂₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • H ↑ • S • H • S ↑ • S ↑ • H ↑ • CZ • S • S • S • H • CZ • CZ • H ↑ • S ↑ • S ↑ • S • H ↑ • S ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • H • S ↑ ≈ ω • ω • ω • ω • ω • ω • H ↑ • S • H • S ↑ • S ↑ • H ↑ • CZ • S • S • S • H • CZ • S • S • S • H ↑ • S ↑ • H • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑
C6-part4 = prove
  (ω • ω • ω • ω • ω • ω • ω • H ↑ • S • H • S ↑ • S ↑ • H ↑ • CZ • S • S • S • H • CZ • CZ • H ↑ • S ↑ • S ↑ • S • H ↑ • S ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • H • S ↑)
  (ω • ω • ω • ω • ω • ω • H ↑ • S • H • S ↑ • S ↑ • H ↑ • CZ • S • S • S • H • CZ • S • S • S • H ↑ • S ↑ • H • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑)
  ( at 23 swap-s-h1
  ∷ at 32 swap-h1-h
  ∷ at 31 swap-s1-h
  ∷ at 30 swap-s1-h
  ∷ at 29 swap-s1-h
  ∷ at 0 (rev (central 7 (H ↑ • S • H • S ↑ • S ↑ • H ↑ • CZ • S • S • S • H • CZ • CZ • H ↑ • S ↑)))
  ∷ at 15 (rev C10)
  ∷ at 12 (rev (rise C3))
  ∷ at 12 (rev C3)
  ∷ at 19 (rev (rise C2))
  ∷ at 20 (rev (rise C3))
  ∷ at 0 (rev C1)
  ∷ at 23 swap-s-s1
  ∷ at 24 swap-s-s1
  ∷ at 25 swap-s-s1
  ∷ at 26 swap-s-h1
  ∷ at 27 swap-s-s1
  ∷ at 28 swap-s-s1
  ∷ at 29 swap-s-s1
  ∷ at 30 swap-s-s1
  ∷ at 31 swap-s-h1
  ∷ at 40 swap-h-s1
  ∷ at 1 (rev (central 7 (H ↑ • S • H • S ↑ • S ↑ • H ↑ • CZ • S • S • S • H • CZ • S • S • S • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑)))
  ∷ at 23 (rev C10)
  ∷ at 29 swap-s1-h
  ∷ at 25 C5
  ∷ at 24 (rise C2)
  ∷ at 23 C5
  ∷ at 0 (rev (central 1 (H ↑ • S • H • S ↑ • S ↑ • H ↑ • CZ • S • S • S • H • CZ • S • S • S)))
  ∷ at 15 (rev (rise U))
  ∷ at 0 (rev C1)
  ∷ at 25 swap-h1-h
  ∷ at 7 (rev (central 1 (H ↑ • S • H • S ↑ • S ↑ • H ↑ • CZ • S • S • S • H • CZ • S • S • S • H ↑ • S ↑ • H)))
  ∷ at 25 (rev (rise V))
  ∷ at 6 (rev (central 1 (H ↑ • S • H • S ↑ • S ↑ • H ↑ • CZ • S • S • S • H • CZ • S • S • S • H ↑ • S ↑ • H • S ↑ • H ↑)))
  ∷ at 26 (rev (rise C4))
  ∷ at 25 (rise C2)
  ∷ at 27 (rev (rise C3))
  ∷ []) E.refl

C6-part5 : (₂₊ n) ⊢ ω • ω • ω • ω • ω • ω • H ↑ • S • H • S ↑ • S ↑ • H ↑ • CZ • S • S • S • H • CZ • S • S • S • H ↑ • S ↑ • H • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ ≈ ω • ω • H ↑ • S • S ↑ • S ↑ • H ↑ • CZ • S • H • S • S • S • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S • S ↑ • H • S ↑ • S ↑ • S ↑ • H ↑
C6-part5 = prove
  (ω • ω • ω • ω • ω • ω • H ↑ • S • H • S ↑ • S ↑ • H ↑ • CZ • S • S • S • H • CZ • S • S • S • H ↑ • S ↑ • H • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑)
  (ω • ω • H ↑ • S • S ↑ • S ↑ • H ↑ • CZ • S • H • S • S • S • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S • S ↑ • H • S ↑ • S ↑ • S ↑ • H ↑)
  ( at 22 swap-s1-h
  ∷ at 21 swap-h1-h
  ∷ at 5 (rev (central 1 (H ↑ • S • H • S ↑ • S ↑ • H ↑ • CZ • S • S • S • H • CZ • S • S • S • H)))
  ∷ at 21 (rev (rise V))
  ∷ at 4 (rev (central 1 (H ↑ • S • H • S ↑ • S ↑ • H ↑ • CZ • S • S • S • H • CZ • S • S • S • H • S ↑ • H ↑ • S ↑ • S ↑ • S ↑)))
  ∷ at 25 (rev (rise U))
  ∷ at 3 (rev (central 1 (H ↑ • S • H • S ↑ • S ↑ • H ↑ • CZ • S • S • S • H • CZ • S • S • S • H • S ↑)))
  ∷ at 20 (rev (rise V))
  ∷ at 5 swap-h-s1
  ∷ at 6 swap-h-s1
  ∷ at 7 swap-h-h1
  ∷ at 8 (rev C5)
  ∷ at 9 C11
  ∷ at 3 (central 7 (H ↑ • S • S ↑ • S ↑ • H ↑ • CZ))
  ∷ at 0 C1
  ∷ at 14 C3
  ∷ at 19 swap-h-s1
  ∷ at 18 swap-s-s1
  ∷ at 13 C2
  ∷ at 15 swap-s-s1
  ∷ at 18 swap-h-s1
  ∷ at 17 swap-s-s1
  ∷ at 16 swap-s-s1
  ∷ at 19 swap-h-h1
  ∷ at 18 swap-s-h1
  ∷ at 17 swap-s-h1
  ∷ at 20 swap-h-s1
  ∷ at 21 swap-h-s1
  ∷ at 12 C5
  ∷ at 21 (rev (rise C3))
  ∷ at 11 swap-s1-s
  ∷ at 15 swap-h1-s
  ∷ at 14 swap-s1-s
  ∷ at 13 swap-s1-s
  ∷ at 12 swap-s1-s
  ∷ at 17 swap-s-s1
  ∷ at 18 swap-s-s1
  ∷ at 20 swap-h-s1
  ∷ []) E.refl

C6-part6 : (₂₊ n) ⊢ ω • ω • H ↑ • S • S ↑ • S ↑ • H ↑ • CZ • S • H • S • S • S • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S • S ↑ • H • S ↑ • S ↑ • S ↑ • H ↑ ≈ ω • ω • ω • ω • ω • ω • ω • S ↑ • CZ • CZ • H ↑ • S ↑ • CZ • H ↑ • CZ • S ↑ • H ↑ • S ↑ • S
C6-part6 = prove
  (ω • ω • H ↑ • S • S ↑ • S ↑ • H ↑ • CZ • S • H • S • S • S • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S • S ↑ • H • S ↑ • S ↑ • S ↑ • H ↑)
  (ω • ω • ω • ω • ω • ω • ω • S ↑ • CZ • CZ • H ↑ • S ↑ • CZ • H ↑ • CZ • S ↑ • H ↑ • S ↑ • S)
  ( at 19 swap-s-s1
  ∷ at 21 swap-h-s1
  ∷ at 22 swap-h-s1
  ∷ at 1 (rev (central 1 (H ↑ • S • S ↑ • S ↑ • H ↑ • CZ • S • H • S • S • S)))
  ∷ at 12 (rev (rise U))
  ∷ at 14 swap-h1-s
  ∷ at 18 swap-h-s1
  ∷ at 19 swap-h-h1
  ∷ at 0 (rev (central 1 (H ↑ • S • S ↑ • S ↑ • H ↑ • CZ • S • H • S • S • S • H ↑ • S ↑ • S)))
  ∷ at 14 (rev (rise V))
  ∷ at 12 swap-s1-s
  ∷ at 11 swap-h1-s
  ∷ at 16 swap-s1-h
  ∷ at 8 C3
  ∷ at 11 swap-h1-h
  ∷ at 10 swap-s1-h
  ∷ at 9 swap-s1-h
  ∷ at 8 swap-h1-h
  ∷ at 7 C2
  ∷ at 0 (rev C1)
  ∷ at 7 (rev (central 1 (H ↑)))
  ∷ at 8 (rev (rise C4))
  ∷ at 7 (rise C2)
  ∷ at 11 swap-s1-s
  ∷ at 10 swap-h1-s
  ∷ at 6 (rev (central 1 (S ↑ • H ↑ • S ↑ • S)))
  ∷ at 10 (rev (rise V))
  ∷ at 0 (rev C1)
  ∷ at 17 swap-s-s1
  ∷ at 18 swap-s-h1
  ∷ at 22 swap-s-h1
  ∷ at 23 swap-s-s1
  ∷ at 24 swap-s-s1
  ∷ at 25 swap-s-h1
  ∷ at 26 swap-s-s1
  ∷ at 7 (rev (central 7 (S ↑ • H ↑ • S ↑)))
  ∷ at 10 (rev C10)
  ∷ at 8 (rev C5)
  ∷ []) E.refl

C6-part7 : (₂₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • S ↑ • CZ • CZ • H ↑ • S ↑ • CZ • H ↑ • CZ • S ↑ • H ↑ • S ↑ • S ≈ S ↑ • CZ
C6-part7 = prove
  (ω • ω • ω • ω • ω • ω • ω • S ↑ • CZ • CZ • H ↑ • S ↑ • CZ • H ↑ • CZ • S ↑ • H ↑ • S ↑ • S)
  (S ↑ • CZ)
  ( at 9 (rev (rise C3))
  ∷ at 9 (rev C3)
  ∷ at 16 (rev (rise C2))
  ∷ at 17 (rev (rise C3))
  ∷ at 12 swap-s-s1
  ∷ at 13 swap-s-s1
  ∷ at 14 swap-s-s1
  ∷ at 15 swap-s-h1
  ∷ at 16 swap-s-s1
  ∷ at 17 swap-s-s1
  ∷ at 18 swap-s-s1
  ∷ at 19 swap-s-s1
  ∷ at 20 swap-s-h1
  ∷ at 0 (rev (central 7 (S ↑ • CZ • S • S • S • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑)))
  ∷ at 12 (rev C10)
  ∷ at 14 C5
  ∷ at 18 swap-s1-s
  ∷ at 17 swap-h1-s
  ∷ at 16 swap-s1-s
  ∷ at 13 (rise C2)
  ∷ at 14 swap-s-s1
  ∷ at 12 C5
  ∷ at 9 (rise C3)
  ∷ at 8 swap-h1-s
  ∷ at 9 (rise C2)
  ∷ at 7 swap-s1-s
  ∷ at 6 swap-s1-s
  ∷ at 5 swap-s1-s
  ∷ at 2 C3
  ∷ at 2 (rise C3)
  ∷ []) E.refl

C6-proof : (₂₊ n) ⊢ CZ • S ↑ ≈ S ↑ • CZ
C6-proof = (P.trans (P.trans C6-part1 (P.trans C6-part2 C6-part3)) (P.trans (P.trans C6-part4 C6-part5) (P.trans C6-part6 C6-part7)))

C6 : Law (₂₊ n)
C6 = pack C6-proof

C7-part1 : (₂₊ n) ⊢ CZ • S ≈ ω • ω • ω • ω • ω • S ↑ • H ↑ • S • H • S • H • CZ • H • CZ • S • H • S • S ↑ • S ↑ • H • S • S • H • S • S ↑ • S ↑ • H ↑ • S ↑ • CZ • S • H ↑
C7-part1 = prove
  (CZ • S)
  (ω • ω • ω • ω • ω • S ↑ • H ↑ • S • H • S • H • CZ • H • CZ • S • H • S • S ↑ • S ↑ • H • S • S • H • S • S ↑ • S ↑ • H ↑ • S ↑ • CZ • S • H ↑)
  ( at 1 (rev (rise C2))
  ∷ at 2 (rev C5)
  ∷ at 0 C10
  ∷ at 12 (rev C2)
  ∷ at 13 swap-h-h1
  ∷ at 14 swap-h-s1
  ∷ at 13 (rev C3)
  ∷ at 6 (rev (central 1 (S ↑ • H ↑ • S)))
  ∷ at 9 (rev C4)
  ∷ at 0 (rev C1)
  ∷ at 29 swap-s-h1
  ∷ at 28 swap-s-h1
  ∷ at 27 swap-s-h1
  ∷ at 31 swap-s1-h
  ∷ at 34 swap-h1-s
  ∷ at 7 (rev (central 7 (S ↑ • H ↑ • S • H • S • H)))
  ∷ at 13 (rev C11)
  ∷ at 16 swap-h1-s
  ∷ at 6 (rev (central 1 (S ↑ • H ↑ • S • H • S • H • CZ • H • CZ • S)))
  ∷ at 16 (rev C4)
  ∷ at 21 swap-s-h1
  ∷ at 20 swap-h-h1
  ∷ at 5 (rev (central 1 (S ↑ • H ↑ • S • H • S • H • CZ • H • CZ • S • H • S • H • S • H ↑)))
  ∷ at 20 (rev V)
  ∷ at 19 (rev (rise C3))
  ∷ at 18 swap-s-s1
  ∷ at 17 swap-h-s1
  ∷ at 19 swap-s-s1
  ∷ at 18 swap-h-s1
  ∷ at 23 swap-h1-s
  ∷ at 22 swap-s1-s
  ∷ at 21 swap-s1-s
  ∷ at 24 swap-h1-h
  ∷ at 23 swap-s1-h
  ∷ at 22 swap-s1-h
  ∷ at 25 swap-h1-s
  ∷ at 24 swap-s1-s
  ∷ at 23 swap-s1-s
  ∷ []) E.refl

C7-part2 : (₂₊ n) ⊢ ω • ω • ω • ω • ω • S ↑ • H ↑ • S • H • S • H • CZ • H • CZ • S • H • S • S ↑ • S ↑ • H • S • S • H • S • S ↑ • S ↑ • H ↑ • S ↑ • CZ • S • H ↑ ≈ ω • ω • ω • ω • ω • ω • ω • H • S ↑ • H ↑ • S • S • H • CZ • H • S • S ↑ • S ↑ • S ↑ • H ↑ • S • H • S • S ↑ • CZ • H • S • S • S • S • H • H ↑ • S
C7-part2 = prove
  (ω • ω • ω • ω • ω • S ↑ • H ↑ • S • H • S • H • CZ • H • CZ • S • H • S • S ↑ • S ↑ • H • S • S • H • S • S ↑ • S ↑ • H ↑ • S ↑ • CZ • S • H ↑)
  (ω • ω • ω • ω • ω • ω • ω • H • S ↑ • H ↑ • S • S • H • CZ • H • S • S ↑ • S ↑ • S ↑ • H ↑ • S • H • S • S ↑ • CZ • H • S • S • S • S • H • H ↑ • S)
  ( at 18 (rev C5)
  ∷ at 20 swap-s1-h
  ∷ at 21 swap-s1-s
  ∷ at 22 swap-s1-s
  ∷ at 25 swap-s-s1
  ∷ at 24 swap-h-s1
  ∷ at 19 (rev C2)
  ∷ at 26 swap-s1-h
  ∷ at 27 swap-s1-s
  ∷ at 20 (rev C3)
  ∷ at 0 (rev C1)
  ∷ at 37 swap-s1-h
  ∷ at 38 swap-s1-s
  ∷ at 6 (rev (central 7 (S ↑ • H ↑ • S • H • S • H • CZ • H • CZ)))
  ∷ at 15 (rev C11)
  ∷ at 14 C5
  ∷ at 13 C2
  ∷ at 12 C5
  ∷ at 6 (rev C2)
  ∷ at 7 swap-h-s1
  ∷ at 8 swap-h-h1
  ∷ at 9 C4
  ∷ at 6 (central 1 (H • S ↑ • H ↑))
  ∷ at 25 swap-s-h1
  ∷ at 25 (rev C2)
  ∷ at 26 (rev C3)
  ∷ at 18 swap-s-s1
  ∷ at 17 swap-h-s1
  ∷ at 16 swap-s-s1
  ∷ at 19 swap-s-s1
  ∷ at 18 swap-h-s1
  ∷ at 17 swap-s-s1
  ∷ at 20 swap-s-s1
  ∷ at 19 swap-h-s1
  ∷ at 18 swap-s-s1
  ∷ at 21 swap-s-h1
  ∷ at 20 swap-h-h1
  ∷ at 19 swap-s-h1
  ∷ []) E.refl

C7-part3 : (₂₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • H • S ↑ • H ↑ • S • S • H • CZ • H • S • S ↑ • S ↑ • S ↑ • H ↑ • S • H • S • S ↑ • CZ • H • S • S • S • S • H • H ↑ • S ≈ ω • H • S ↑ • H ↑ • S • S • H • CZ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • S • S • S • H • S • S • S • S ↑ • S ↑ • S ↑ • CZ • H • CZ • CZ • H • CZ • H ↑ • S • S • S • H • S
C7-part3 = prove
  (ω • ω • ω • ω • ω • ω • ω • H • S ↑ • H ↑ • S • S • H • CZ • H • S • S ↑ • S ↑ • S ↑ • H ↑ • S • H • S • S ↑ • CZ • H • S • S • S • S • H • H ↑ • S)
  (ω • H • S ↑ • H ↑ • S • S • H • CZ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • S • S • S • H • S • S • S • S ↑ • S ↑ • S ↑ • CZ • H • CZ • CZ • H • CZ • H ↑ • S • S • S • H • S)
  ( at 30 swap-h-h1
  ∷ at 29 swap-s-h1
  ∷ at 28 swap-s-h1
  ∷ at 27 swap-s-h1
  ∷ at 0 (rev (central 7 (H • S ↑ • H ↑ • S • S • H • CZ • H • S • S ↑ • S ↑ • S ↑ • H ↑)))
  ∷ at 13 (rev C11)
  ∷ at 8 swap-s-s1
  ∷ at 7 swap-h-s1
  ∷ at 9 swap-s-s1
  ∷ at 8 swap-h-s1
  ∷ at 10 swap-s-s1
  ∷ at 9 swap-h-s1
  ∷ at 11 swap-s-h1
  ∷ at 10 swap-h-h1
  ∷ at 11 (rev C5)
  ∷ at 12 (rev (rise C3))
  ∷ at 0 (rev C1)
  ∷ at 7 (rev (central 1 (H • S ↑ • H ↑ • S • S • H • CZ • S ↑ • S ↑ • S ↑ • H ↑ • CZ)))
  ∷ at 19 (rev C4)
  ∷ at 24 swap-s-s1
  ∷ at 23 swap-h-s1
  ∷ at 22 swap-s-s1
  ∷ at 25 swap-s-s1
  ∷ at 26 swap-s-s1
  ∷ at 27 swap-s-s1
  ∷ at 19 U
  ∷ at 7 (central 1 (H • S ↑ • H ↑ • S • S • H • CZ • S ↑ • S ↑ • S ↑ • H ↑ • CZ))
  ∷ at 0 C1
  ∷ at 0 (rev C1)
  ∷ at 29 swap-h-s1
  ∷ at 28 swap-s-s1
  ∷ at 30 swap-h-s1
  ∷ at 29 swap-s-s1
  ∷ at 32 swap-s1-s
  ∷ at 40 swap-h1-s
  ∷ at 1 (rev (central 7 (H • S ↑ • H ↑ • S • S • H • CZ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • S • S • S • H • S • S • S • S ↑ • S ↑ • S ↑)))
  ∷ at 23 (rev C11)
  ∷ at 29 swap-s-h1
  ∷ []) E.refl

C7-part4 : (₂₊ n) ⊢ ω • H • S ↑ • H ↑ • S • S • H • CZ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • S • S • S • H • S • S • S • S ↑ • S ↑ • S ↑ • CZ • H • CZ • CZ • H • CZ • H ↑ • S • S • S • H • S ≈ ω • ω • ω • ω • ω • ω • H • S ↑ • H ↑ • S • S • H • CZ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • H • S ↑ • S • S • S ↑ • S • H • S • S • S • S • S ↑ • H ↑ • S • H • S • S • S
C7-part4 = prove
  (ω • H • S ↑ • H ↑ • S • S • H • CZ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • S • S • S • H • S • S • S • S ↑ • S ↑ • S ↑ • CZ • H • CZ • CZ • H • CZ • H ↑ • S • S • S • H • S)
  (ω • ω • ω • ω • ω • ω • H • S ↑ • H ↑ • S • S • H • CZ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • H • S ↑ • S • S • S ↑ • S • H • S • S • S • S • S ↑ • H ↑ • S • H • S • S • S)
  ( at 25 C5
  ∷ at 24 C2
  ∷ at 23 C5
  ∷ at 23 swap-h1-s
  ∷ at 22 swap-s1-s
  ∷ at 21 swap-s1-s
  ∷ at 24 swap-h1-s
  ∷ at 23 swap-s1-s
  ∷ at 22 swap-s1-s
  ∷ at 0 (rev (central 1 (H • S ↑ • H ↑ • S • S • H • CZ • S ↑ • S ↑ • S ↑ • H ↑ • CZ)))
  ∷ at 12 (rev U)
  ∷ at 0 (rev C1)
  ∷ at 22 swap-h-s1
  ∷ at 25 swap-s-s1
  ∷ at 24 swap-s-s1
  ∷ at 23 swap-h-s1
  ∷ at 28 swap-h1-s
  ∷ at 27 swap-s1-s
  ∷ at 29 swap-h1-h
  ∷ at 28 swap-s1-h
  ∷ at 7 (rev (central 1 (H • S ↑ • H ↑ • S • S • H • CZ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • H • S • S ↑ • S ↑)))
  ∷ at 23 (rev V)
  ∷ at 25 swap-s-s1
  ∷ at 26 swap-s-h1
  ∷ at 6 (rev (central 1 (H • S ↑ • H ↑ • S • S • H • CZ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • H • S • S ↑ • S ↑ • S • H)))
  ∷ at 24 (rev C4)
  ∷ at 21 swap-s1-s
  ∷ at 22 swap-s1-h
  ∷ at 23 swap-s1-h
  ∷ at 29 swap-s-s1
  ∷ at 28 swap-h-s1
  ∷ at 27 swap-s-s1
  ∷ at 30 swap-s-h1
  ∷ at 29 swap-h-h1
  ∷ at 28 swap-s-h1
  ∷ at 22 C2
  ∷ at 25 (rev C3)
  ∷ at 19 swap-s-s1
  ∷ []) E.refl

C7-part5 : (₂₊ n) ⊢ ω • ω • ω • ω • ω • ω • H • S ↑ • H ↑ • S • S • H • CZ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • H • S ↑ • S • S • S ↑ • S • H • S • S • S • S • S ↑ • H ↑ • S • H • S • S • S ≈ ω • ω • H • S ↑ • S • S • H • CZ • S ↑ • H ↑ • S • S ↑ • CZ • CZ • S ↑ • S • S ↑ • S ↑ • H ↑ • S • H • S • S • H
C7-part5 = prove
  (ω • ω • ω • ω • ω • ω • H • S ↑ • H ↑ • S • S • H • CZ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • H • S ↑ • S • S • S ↑ • S • H • S • S • S • S • S ↑ • H ↑ • S • H • S • S • S)
  (ω • ω • H • S ↑ • S • S • H • CZ • S ↑ • H ↑ • S • S ↑ • CZ • CZ • S ↑ • S • S ↑ • S ↑ • H ↑ • S • H • S • S • H)
  ( at 18 swap-h-s1
  ∷ at 22 swap-s1-s
  ∷ at 23 swap-s1-h
  ∷ at 28 swap-s-s1
  ∷ at 27 swap-s-s1
  ∷ at 29 swap-s-h1
  ∷ at 28 swap-s-h1
  ∷ at 5 (rev (central 1 (H • S ↑ • H ↑ • S • S • H • CZ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • S ↑)))
  ∷ at 18 (rev V)
  ∷ at 4 (rev (central 1 (H • S ↑ • H ↑ • S • S • H • CZ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • S ↑ • S • H • S • S ↑ • S • S • S ↑ • H ↑)))
  ∷ at 25 (rev U)
  ∷ at 19 swap-s-s1
  ∷ at 18 swap-h-s1
  ∷ at 24 swap-h1-h
  ∷ at 23 swap-s1-h
  ∷ at 3 (rev (central 1 (H • S ↑ • H ↑ • S • S • H • CZ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • S ↑ • S • S ↑)))
  ∷ at 18 (rev V)
  ∷ at 5 swap-h1-s
  ∷ at 6 swap-h1-s
  ∷ at 7 swap-h1-h
  ∷ at 8 (rev C5)
  ∷ at 9 C10
  ∷ at 3 (central 7 (H • S ↑ • S • S • H • CZ))
  ∷ at 0 C1
  ∷ at 21 swap-s-s1
  ∷ at 25 swap-s-s1
  ∷ at 24 swap-h-s1
  ∷ at 23 swap-s-s1
  ∷ at 22 swap-s-s1
  ∷ at 26 swap-s-h1
  ∷ at 25 swap-h-h1
  ∷ at 24 swap-s-h1
  ∷ at 23 swap-s-h1
  ∷ at 14 (rise C3)
  ∷ at 19 swap-h1-s
  ∷ at 18 swap-s1-s
  ∷ at 17 swap-s1-s
  ∷ at 13 (rise C2)
  ∷ []) E.refl

C7-part6 : (₂₊ n) ⊢ ω • ω • H • S ↑ • S • S • H • CZ • S ↑ • H ↑ • S • S ↑ • CZ • CZ • S ↑ • S • S ↑ • S ↑ • H ↑ • S • H • S • S • H ≈ ω • ω • ω • ω • ω • ω • ω • S • H • S • S ↑ • H • S • S • S • H • CZ • S ↑ • H • S • S • H • S
C7-part6 = prove
  (ω • ω • H • S ↑ • S • S • H • CZ • S ↑ • H ↑ • S • S ↑ • CZ • CZ • S ↑ • S • S ↑ • S ↑ • H ↑ • S • H • S • S • H)
  (ω • ω • ω • ω • ω • ω • ω • S • H • S • S ↑ • H • S • S • S • H • CZ • S ↑ • H • S • S • H • S)
  ( at 18 swap-h1-s
  ∷ at 17 swap-s1-s
  ∷ at 16 swap-s1-s
  ∷ at 19 swap-h1-h
  ∷ at 18 swap-s1-h
  ∷ at 17 swap-s1-h
  ∷ at 20 swap-h1-s
  ∷ at 19 swap-s1-s
  ∷ at 21 swap-h1-s
  ∷ at 12 C5
  ∷ at 12 swap-s1-s
  ∷ at 11 swap-s1-s
  ∷ at 13 swap-s1-s
  ∷ at 12 swap-s1-s
  ∷ at 15 swap-h-s1
  ∷ at 17 swap-s-s1
  ∷ at 16 swap-h-s1
  ∷ at 20 swap-h1-h
  ∷ at 13 (rise C3)
  ∷ at 16 swap-h-h1
  ∷ at 15 swap-s-h1
  ∷ at 14 swap-s-h1
  ∷ at 13 swap-h-h1
  ∷ at 12 swap-s-h1
  ∷ at 11 swap-s-h1
  ∷ at 10 swap-s-h1
  ∷ at 9 (rise C2)
  ∷ at 13 (rev C3)
  ∷ at 1 (rev (central 1 (H • S ↑ • S • S • H • CZ • S ↑)))
  ∷ at 8 (rev U)
  ∷ at 0 (rev (central 1 (H • S ↑ • S • S • H • CZ • S ↑ • H • S)))
  ∷ at 9 (rev V)
  ∷ at 0 (rev C1)
  ∷ at 7 (rev (central 1 (H)))
  ∷ at 8 (rev C4)
  ∷ at 7 C2
  ∷ at 11 swap-s-s1
  ∷ at 10 swap-h-s1
  ∷ []) E.refl

C7-part7 : (₂₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • S • H • S • S ↑ • H • S • S • S • H • CZ • S ↑ • H • S • S • H • S ≈ ω • ω • ω • ω • ω • ω • ω • ω • S • CZ • S • S • S • H • S • S • S • S • S ↑ • S ↑ • H • S ↑ • S • S ↑
C7-part7 = prove
  (ω • ω • ω • ω • ω • ω • ω • S • H • S • S ↑ • H • S • S • S • H • CZ • S ↑ • H • S • S • H • S)
  (ω • ω • ω • ω • ω • ω • ω • ω • S • CZ • S • S • S • H • S • S • S • S • S ↑ • S ↑ • H • S ↑ • S • S ↑)
  ( at 6 (rev (central 1 (S • H • S • S ↑)))
  ∷ at 10 (rev V)
  ∷ at 0 (rev C1)
  ∷ at 17 swap-s1-s
  ∷ at 18 swap-s1-h
  ∷ at 19 swap-s1-s
  ∷ at 22 swap-s1-h
  ∷ at 23 swap-s1-s
  ∷ at 24 swap-s1-s
  ∷ at 25 swap-s1-h
  ∷ at 26 swap-s1-s
  ∷ at 7 (rev (central 7 (S • H • S)))
  ∷ at 10 (rev C11)
  ∷ at 8 (rev C5)
  ∷ at 9 (rev (rise C3))
  ∷ at 6 (rev (central 1 (S • CZ)))
  ∷ at 8 (rev C4)
  ∷ at 8 U
  ∷ at 6 (central 1 (S • CZ))
  ∷ at 18 swap-s-s1
  ∷ at 17 swap-h-s1
  ∷ at 16 swap-s-s1
  ∷ at 19 swap-s-s1
  ∷ at 18 swap-h-s1
  ∷ at 17 swap-s-s1
  ∷ at 20 swap-s-s1
  ∷ at 19 swap-h-s1
  ∷ at 18 swap-s-s1
  ∷ at 0 (rev (central 7 (S • CZ • S • S • S • H • S • S • S • S ↑ • S ↑ • S ↑)))
  ∷ at 12 (rev C11)
  ∷ at 14 C5
  ∷ at 13 C2
  ∷ at 12 C5
  ∷ at 0 (rev C1)
  ∷ at 19 swap-s1-s
  ∷ at 18 swap-s1-s
  ∷ at 17 swap-s1-s
  ∷ at 20 swap-s1-h
  ∷ []) E.refl

C7-part8 : (₂₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • ω • S • CZ • S • S • S • H • S • S • S • S • S ↑ • S ↑ • H • S ↑ • S • S ↑ ≈ S • CZ
C7-part8 = prove
  (ω • ω • ω • ω • ω • ω • ω • ω • S • CZ • S • S • S • H • S • S • S • S • S ↑ • S ↑ • H • S ↑ • S • S ↑)
  (S • CZ)
  ( at 19 swap-s1-h
  ∷ at 18 swap-s1-h
  ∷ at 21 swap-s1-s
  ∷ at 20 swap-s1-s
  ∷ at 19 swap-s1-s
  ∷ at 7 (rev (central 1 (S • CZ)))
  ∷ at 9 (rev U)
  ∷ at 9 C4
  ∷ at 7 (central 1 (S • CZ))
  ∷ at 0 C1
  ∷ at 2 (rise C3)
  ∷ []) E.refl

C7-proof : (₂₊ n) ⊢ CZ • S ≈ S • CZ
C7-proof = (P.trans (P.trans (P.trans C7-part1 C7-part2) (P.trans C7-part3 C7-part4)) (P.trans (P.trans C7-part5 C7-part6) (P.trans C7-part7 C7-part8)))

C7 : Law (₂₊ n)
C7 = pack C7-proof

C8-proof : (₂₊ n) ⊢ CZ • H ↑ • S ↑ • S ↑ • H ↑ ≈ H ↑ • S ↑ • S • S ↑ • S • H ↑ • CZ
C8-proof = prove
  (CZ • H ↑ • S ↑ • S ↑ • H ↑)
  (H ↑ • S ↑ • S • S ↑ • S • H ↑ • CZ)
  ( at 5 (rev C5)
  ∷ at 4 (rev C5)
  ∷ at 3 (rev C6)
  ∷ at 2 (rev C6)
  ∷ at 5 C10
  ∷ at 0 (central 7 (CZ • H ↑ • CZ • S ↑ • S ↑))
  ∷ at 7 C10
  ∷ at 0 C1
  ∷ at 12 (rise C3)
  ∷ at 13 swap-s-s1
  ∷ at 11 (rise C2)
  ∷ at 11 swap-s1-s
  ∷ at 10 C7
  ∷ at 11 C6
  ∷ at 12 C5
  ∷ at 11 (rise V)
  ∷ at 6 (central 1 (S ↑ • H ↑ • S • S ↑ • S))
  ∷ at 7 (rev (rise C2))
  ∷ at 10 swap-h1-s
  ∷ at 9 swap-s1-s
  ∷ at 8 swap-h1-s
  ∷ at 13 swap-s-h1
  ∷ at 14 swap-s-s1
  ∷ at 15 swap-s-s1
  ∷ at 9 (rise C4)
  ∷ at 7 (central 1 (H ↑ • S))
  ∷ at 0 C1
  ∷ at 1 swap-s-s1
  ∷ at 3 swap-s-s1
  ∷ []) E.refl

C8 : Law (₂₊ n)
C8 = pack C8-proof

C9-proof : (₂₊ n) ⊢ CZ • H • S • S • H ≈ H • S • S • S ↑ • S ↑ • H • CZ
C9-proof = prove
  (CZ • H • S • S • H)
  (H • S • S • S ↑ • S ↑ • H • CZ)
  ( at 5 (rev C5)
  ∷ at 4 (rev C5)
  ∷ at 3 (rev C7)
  ∷ at 2 (rev C7)
  ∷ at 5 C11
  ∷ at 0 (central 7 (CZ • H • CZ • S • S))
  ∷ at 7 C11
  ∷ at 0 C1
  ∷ at 12 C3
  ∷ at 11 C2
  ∷ at 10 C7
  ∷ at 11 C6
  ∷ at 12 C5
  ∷ at 10 swap-s-s1
  ∷ at 11 V
  ∷ at 6 (central 1 (S • H • S • S ↑ • S ↑))
  ∷ at 7 (rev C2)
  ∷ at 13 swap-s1-h
  ∷ at 12 swap-s1-h
  ∷ at 14 swap-s1-s
  ∷ at 13 swap-s1-s
  ∷ at 15 swap-s1-s
  ∷ at 14 swap-s1-s
  ∷ at 16 swap-s1-s
  ∷ at 15 swap-s1-s
  ∷ at 8 C4
  ∷ at 7 (central 1 (H))
  ∷ at 0 C1
  ∷ []) E.refl

C9 : Law (₂₊ n)
C9 = pack C9-proof

J-part1 : (₂₊ n) ⊢ CZ • H • H ↑ • CZ • H • H ↑ • CZ • H ≈ ω • ω • ω • ω • ω • ω • ω • ω • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S • S ↑ • S • S • S ↑ • S ↑ • CZ • H ↑ • CZ • H ↑ • S ↑ • H • CZ • H • H ↑ • CZ • H
J-part1 = prove
  (CZ • H • H ↑ • CZ • H • H ↑ • CZ • H)
  (ω • ω • ω • ω • ω • ω • ω • ω • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S • S ↑ • S • S • S ↑ • S ↑ • CZ • H ↑ • CZ • H ↑ • S ↑ • H • CZ • H • H ↑ • CZ • H)
  ( at 0 (rev (rise C2))
  ∷ at 1 (rev C5)
  ∷ at 5 swap-h-h1
  ∷ at 2 C10
  ∷ at 0 (central 7 (H ↑ • CZ))
  ∷ at 6 (rev (central 1 (H ↑ • CZ • S ↑ • H ↑ • S • S ↑ • CZ • H ↑ • S ↑ • H ↑)))
  ∷ at 16 (rev (rise C4))
  ∷ at 15 (rise C2)
  ∷ at 12 C8
  ∷ at 18 C6
  ∷ at 15 swap-s1-s
  ∷ at 16 (rise V)
  ∷ at 6 (central 1 (H ↑ • CZ • S ↑ • H ↑ • S • S ↑ • H ↑ • S ↑ • S • S))
  ∷ at 10 swap-h1-s
  ∷ at 14 swap-s1-s
  ∷ at 13 swap-h1-s
  ∷ at 12 swap-s1-s
  ∷ at 11 swap-h1-s
  ∷ at 16 swap-s-h1
  ∷ at 17 swap-s-s1
  ∷ at 18 swap-s-s1
  ∷ at 12 (rise C4)
  ∷ at 7 (central 1 (H ↑ • CZ • S ↑ • S • S))
  ∷ at 0 C1
  ∷ at 2 swap-s1-s
  ∷ at 5 swap-s1-s
  ∷ at 1 C7
  ∷ at 3 swap-s1-s
  ∷ at 4 swap-s1-s
  ∷ at 2 C7
  ∷ at 3 C7
  ∷ at 4 C6
  ∷ at 5 C6
  ∷ at 6 C6
  ∷ at 0 (rev (rise C3))
  ∷ at 0 (rev C1)
  ∷ at 15 swap-s-s1
  ∷ at 14 swap-s-s1
  ∷ []) E.refl

J-part2 : (₂₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • ω • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S • S ↑ • S • S • S ↑ • S ↑ • CZ • H ↑ • CZ • H ↑ • S ↑ • H • CZ • H • H ↑ • CZ • H ≈ ω • ω • ω • ω • ω • ω • S ↑ • H ↑ • S ↑ • H ↑ • S • S • S • CZ • H ↑ • CZ • H • CZ • H ↑ • ω • S ↑ • H ↑ • S • S • S • CZ • H • CZ • H
J-part2 = prove
  (ω • ω • ω • ω • ω • ω • ω • ω • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S • S ↑ • S • S • S ↑ • S ↑ • CZ • H ↑ • CZ • H ↑ • S ↑ • H • CZ • H • H ↑ • CZ • H)
  (ω • ω • ω • ω • ω • ω • S ↑ • H ↑ • S ↑ • H ↑ • S • S • S • CZ • H ↑ • CZ • H • CZ • H ↑ • ω • S ↑ • H ↑ • S • S • S • CZ • H • CZ • H)
  ( at 13 swap-s-s1
  ∷ at 16 swap-s-s1
  ∷ at 15 swap-s-s1
  ∷ at 14 swap-s-s1
  ∷ at 17 swap-s-s1
  ∷ at 16 swap-s-s1
  ∷ at 15 swap-s-s1
  ∷ at 7 (rev (central 1 (S ↑)))
  ∷ at 8 (rev (rise U))
  ∷ at 18 swap-s1-h
  ∷ at 21 swap-h-h1
  ∷ at 19 (rev C6)
  ∷ at 17 swap-h1-h
  ∷ at 21 swap-h1-h
  ∷ at 20 swap-s1-h
  ∷ at 18 (rev C5)
  ∷ at 22 swap-h-s1
  ∷ at 23 swap-h-h1
  ∷ at 19 C10
  ∷ at 7 (central 7 (S ↑ • H ↑ • S ↑ • H ↑ • S • S • S • CZ • H ↑ • CZ • H • CZ))
  ∷ at 0 C1
  ∷ at 22 C8
  ∷ at 20 swap-s-s1
  ∷ at 21 swap-s-h1
  ∷ at 23 swap-s1-s
  ∷ at 25 swap-s1-s
  ∷ at 24 swap-s1-s
  ∷ at 18 (rev (rise C2))
  ∷ at 26 swap-s-s1
  ∷ at 25 swap-s-s1
  ∷ at 24 swap-s-s1
  ∷ at 27 swap-s-s1
  ∷ at 26 swap-s-s1
  ∷ at 25 swap-s-s1
  ∷ at 28 swap-s-h1
  ∷ at 27 swap-s-h1
  ∷ at 26 swap-s-h1
  ∷ at 19 (rise C4)
  ∷ []) E.refl

J-part3 : (₂₊ n) ⊢ ω • ω • ω • ω • ω • ω • S ↑ • H ↑ • S ↑ • H ↑ • S • S • S • CZ • H ↑ • CZ • H • CZ • H ↑ • ω • S ↑ • H ↑ • S • S • S • CZ • H • CZ • H ≈ ω • ω • ω • ω • ω • ω • S ↑ • H ↑ • S ↑ • H ↑ • S • S • S • S • CZ • S ↑ • S • S ↑ • H ↑ • S ↑ • CZ • H • S • CZ • H ↑ • S ↑ • CZ • H • CZ • H
J-part3 = prove
  (ω • ω • ω • ω • ω • ω • S ↑ • H ↑ • S ↑ • H ↑ • S • S • S • CZ • H ↑ • CZ • H • CZ • H ↑ • ω • S ↑ • H ↑ • S • S • S • CZ • H • CZ • H)
  (ω • ω • ω • ω • ω • ω • S ↑ • H ↑ • S ↑ • H ↑ • S • S • S • S • CZ • S ↑ • S • S ↑ • H ↑ • S ↑ • CZ • H • S • CZ • H ↑ • S ↑ • CZ • H • CZ • H)
  ( at 6 (central 1 (S ↑ • H ↑ • S ↑ • H ↑ • S • S • S • CZ • H ↑ • CZ • H • CZ • H ↑))
  ∷ at 6 (rev (central 1 (S ↑ • H ↑ • S ↑ • H ↑ • S • S • S • CZ • H ↑ • CZ • H • CZ • H ↑ • S ↑ • H ↑)))
  ∷ at 21 (rev (rise C4))
  ∷ at 26 swap-s1-s
  ∷ at 27 swap-s1-s
  ∷ at 28 swap-s1-s
  ∷ at 20 (rise C2)
  ∷ at 26 swap-s-s1
  ∷ at 25 swap-s-s1
  ∷ at 24 swap-s-s1
  ∷ at 17 C8
  ∷ at 21 swap-s-h1
  ∷ at 22 (rev C7)
  ∷ at 23 swap-s-s1
  ∷ at 24 swap-s-h1
  ∷ at 25 swap-s-s1
  ∷ at 26 C3
  ∷ at 22 C6
  ∷ at 16 swap-h-h1
  ∷ at 17 swap-h-s1
  ∷ at 19 swap-s-s1
  ∷ at 18 swap-h-s1
  ∷ at 20 swap-s-h1
  ∷ at 19 swap-h-h1
  ∷ at 21 swap-s-s1
  ∷ at 20 swap-h-s1
  ∷ at 15 C8
  ∷ at 21 C6
  ∷ at 17 swap-s-s1
  ∷ at 19 swap-s-h1
  ∷ at 18 swap-s-h1
  ∷ at 14 (rise C2)
  ∷ at 16 swap-h1-s
  ∷ at 15 swap-s1-s
  ∷ at 14 swap-s1-s
  ∷ at 13 C7
  ∷ at 17 swap-h1-s
  ∷ at 16 swap-s1-s
  ∷ []) E.refl

J-part4 : (₂₊ n) ⊢ ω • ω • ω • ω • ω • ω • S ↑ • H ↑ • S ↑ • H ↑ • S • S • S • S • CZ • S ↑ • S • S ↑ • H ↑ • S ↑ • CZ • H • S • CZ • H ↑ • S ↑ • CZ • H • CZ • H ≈ ω • ω • ω • ω • ω • ω • H ↑ • S ↑ • S • CZ • H ↑ • S ↑ • CZ • H • S • CZ • H ↑ • S • H • S • H • S • H • S • S • S • H • CZ • H • S
J-part4 = prove
  (ω • ω • ω • ω • ω • ω • S ↑ • H ↑ • S ↑ • H ↑ • S • S • S • S • CZ • S ↑ • S • S ↑ • H ↑ • S ↑ • CZ • H • S • CZ • H ↑ • S ↑ • CZ • H • CZ • H)
  (ω • ω • ω • ω • ω • ω • H ↑ • S ↑ • S • CZ • H ↑ • S ↑ • CZ • H • S • CZ • H ↑ • S • H • S • H • S • H • S • S • S • H • CZ • H • S)
  ( at 15 swap-s1-s
  ∷ at 14 C7
  ∷ at 15 C6
  ∷ at 16 C6
  ∷ at 6 (rev (rise C2))
  ∷ at 16 swap-s-s1
  ∷ at 15 swap-s-s1
  ∷ at 14 swap-s-s1
  ∷ at 13 swap-s-s1
  ∷ at 12 swap-s-s1
  ∷ at 17 swap-s-s1
  ∷ at 16 swap-s-s1
  ∷ at 15 swap-s-s1
  ∷ at 14 swap-s-s1
  ∷ at 13 swap-s-s1
  ∷ at 7 (rise C4)
  ∷ at 6 (central 1 (H ↑))
  ∷ at 9 C3
  ∷ at 19 C11
  ∷ at 7 (central 7 (H ↑ • S ↑ • S • CZ • H ↑ • S ↑ • CZ • H • S • CZ • H ↑ • S ↑))
  ∷ at 0 C1
  ∷ at 5 (rev (central 1 (H ↑ • S ↑ • S • CZ • H ↑ • S ↑ • CZ • H • S • CZ • H ↑ • S ↑ • S • H • S • S ↑ • CZ • H • S • H)))
  ∷ at 25 (rev C4)
  ∷ at 24 C2
  ∷ at 21 C9
  ∷ at 27 C7
  ∷ at 16 swap-s1-s
  ∷ at 17 swap-s1-h
  ∷ at 18 swap-s1-s
  ∷ at 23 swap-s-s1
  ∷ at 22 swap-s-s1
  ∷ at 21 swap-h-s1
  ∷ at 24 swap-s-s1
  ∷ at 23 swap-s-s1
  ∷ at 22 swap-h-s1
  ∷ at 19 (rise C3)
  ∷ at 21 V
  ∷ at 5 (central 1 (H ↑ • S ↑ • S • CZ • H ↑ • S ↑ • CZ • H • S • CZ • H ↑ • S • H • S • H • S))
  ∷ []) E.refl

J-part5 : (₂₊ n) ⊢ ω • ω • ω • ω • ω • ω • H ↑ • S ↑ • S • CZ • H ↑ • S ↑ • CZ • H • S • CZ • H ↑ • S • H • S • H • S • H • S • S • S • H • CZ • H • S ≈ ω • ω • ω • ω • ω • ω • S ↑ • H ↑ • S ↑ • H ↑ • CZ • S ↑ • S ↑ • H ↑ • H • CZ • H ↑ • H • S • CZ • H • S
J-part5 = prove
  (ω • ω • ω • ω • ω • ω • H ↑ • S ↑ • S • CZ • H ↑ • S ↑ • CZ • H • S • CZ • H ↑ • S • H • S • H • S • H • S • S • S • H • CZ • H • S)
  (ω • ω • ω • ω • ω • ω • S ↑ • H ↑ • S ↑ • H ↑ • CZ • S ↑ • S ↑ • H ↑ • H • CZ • H ↑ • H • S • CZ • H • S)
  ( at 18 C4
  ∷ at 6 (central 1 (H ↑ • S ↑ • S • CZ • H ↑ • S ↑ • CZ • H • S • CZ • H ↑ • S))
  ∷ at 15 (rev C7)
  ∷ at 16 swap-s-h1
  ∷ at 17 C3
  ∷ at 13 C11
  ∷ at 7 (central 7 (H ↑ • S ↑ • S • CZ • H ↑ • S ↑))
  ∷ at 0 C1
  ∷ at 5 (rev (central 1 (H ↑ • S ↑ • S • CZ • H ↑ • S ↑ • S • H • S • S ↑ • CZ • H • S • H ↑ • H)))
  ∷ at 20 (rev C4)
  ∷ at 19 C2
  ∷ at 18 swap-h1-s
  ∷ at 19 swap-h1-h
  ∷ at 15 C9
  ∷ at 22 swap-h1-s
  ∷ at 21 C7
  ∷ at 10 swap-s1-s
  ∷ at 11 swap-s1-h
  ∷ at 12 swap-s1-s
  ∷ at 17 swap-s-s1
  ∷ at 16 swap-s-s1
  ∷ at 15 swap-h-s1
  ∷ at 18 swap-s-s1
  ∷ at 17 swap-s-s1
  ∷ at 16 swap-h-s1
  ∷ at 13 (rise C3)
  ∷ at 15 V
  ∷ at 5 (central 1 (H ↑ • S ↑ • S • CZ • H ↑ • S • H • S • H • S))
  ∷ at 12 C4
  ∷ at 6 (central 1 (H ↑ • S ↑ • S • CZ • H ↑ • S))
  ∷ at 9 (rev C7)
  ∷ at 10 swap-s-h1
  ∷ at 11 C3
  ∷ at 6 (rev (central 1 (H ↑)))
  ∷ at 7 (rev (rise C4))
  ∷ at 6 (rise C2)
  ∷ at 11 (rev C6)
  ∷ at 10 (rev C6)
  ∷ []) E.refl

J-part6 : (₂₊ n) ⊢ ω • ω • ω • ω • ω • ω • S ↑ • H ↑ • S ↑ • H ↑ • CZ • S ↑ • S ↑ • H ↑ • H • CZ • H ↑ • H • S • CZ • H • S ≈ ω • ω • ω • ω • ω • ω • H ↑ • CZ • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • S ↑ • H ↑ • H • S • CZ • S ↑ • H ↑ • S ↑ • CZ • H • CZ
J-part6 = prove
  (ω • ω • ω • ω • ω • ω • S ↑ • H ↑ • S ↑ • H ↑ • CZ • S ↑ • S ↑ • H ↑ • H • CZ • H ↑ • H • S • CZ • H • S)
  (ω • ω • ω • ω • ω • ω • H ↑ • CZ • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • S ↑ • H ↑ • H • S • CZ • S ↑ • H ↑ • S ↑ • CZ • H • CZ)
  ( at 15 (rev C3)
  ∷ at 11 (rev (rise C2))
  ∷ at 20 (rev C7)
  ∷ at 15 swap-h1-h
  ∷ at 14 swap-s1-h
  ∷ at 13 swap-s1-h
  ∷ at 12 swap-h1-h
  ∷ at 16 swap-h1-s
  ∷ at 15 swap-s1-s
  ∷ at 14 swap-s1-s
  ∷ at 13 swap-h1-s
  ∷ at 17 swap-h1-s
  ∷ at 16 swap-s1-s
  ∷ at 18 swap-h1-s
  ∷ at 21 swap-s-h1
  ∷ at 14 (rev C8)
  ∷ at 18 (rise C2)
  ∷ at 0 (rev C1)
  ∷ at 25 swap-s1-s
  ∷ at 26 swap-s1-h
  ∷ at 27 swap-s1-s
  ∷ at 7 (rev (central 7 (S ↑ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • H • S • CZ • H ↑ • S ↑)))
  ∷ at 18 (rev C11)
  ∷ at 8 (rise U)
  ∷ at 7 (central 1 (S ↑))
  ∷ at 0 C1
  ∷ at 0 (rise C3)
  ∷ at 3 (rev C6)
  ∷ at 2 (rev C6)
  ∷ at 1 (rev C6)
  ∷ at 0 (rev C1)
  ∷ at 7 (rev (central 1 (H ↑ • CZ • S ↑)))
  ∷ at 10 (rev (rise C4))
  ∷ at 6 (rev (central 1 (H ↑ • CZ • S ↑ • H ↑ • S ↑ • H ↑ • S ↑)))
  ∷ at 13 (rev (rise V))
  ∷ at 15 swap-s1-h
  ∷ at 16 swap-s1-s
  ∷ at 17 (rev C6)
  ∷ []) E.refl

J-part7 : (₂₊ n) ⊢ ω • ω • ω • ω • ω • ω • H ↑ • CZ • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • S ↑ • H ↑ • H • S • CZ • S ↑ • H ↑ • S ↑ • CZ • H • CZ ≈ ω • ω • ω • ω • ω • ω • ω • H ↑ • CZ • S ↑ • H ↑ • S ↑ • H • H ↑ • CZ • S ↑ • H ↑ • H • CZ
J-part7 = prove
  (ω • ω • ω • ω • ω • ω • H ↑ • CZ • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • S ↑ • H ↑ • H • S • CZ • S ↑ • H ↑ • S ↑ • CZ • H • CZ)
  (ω • ω • ω • ω • ω • ω • ω • H ↑ • CZ • S ↑ • H ↑ • S ↑ • H • H ↑ • CZ • S ↑ • H ↑ • H • CZ)
  ( at 18 (rev C3)
  ∷ at 21 swap-s-s1
  ∷ at 20 swap-s-s1
  ∷ at 19 swap-s-s1
  ∷ at 22 swap-s-h1
  ∷ at 21 swap-s-h1
  ∷ at 20 swap-s-h1
  ∷ at 23 swap-s-s1
  ∷ at 22 swap-s-s1
  ∷ at 21 swap-s-s1
  ∷ at 17 C7
  ∷ at 14 swap-h1-h
  ∷ at 13 swap-s1-h
  ∷ at 12 swap-s1-h
  ∷ at 11 swap-h1-h
  ∷ at 15 swap-h1-s
  ∷ at 14 swap-s1-s
  ∷ at 16 swap-h1-s
  ∷ at 12 (rev C8)
  ∷ at 15 (rev (rise C2))
  ∷ at 16 (rise C4)
  ∷ at 6 (central 1 (H ↑ • CZ • S ↑ • H ↑ • S ↑ • H • CZ • H ↑ • S ↑ • H ↑))
  ∷ at 6 (rev (central 1 (H ↑ • CZ • S ↑ • H ↑ • S ↑ • H • CZ • H ↑)))
  ∷ at 14 (rev (rise C4))
  ∷ at 13 (rise C2)
  ∷ at 19 swap-h1-s
  ∷ at 18 swap-s1-s
  ∷ at 17 swap-s1-s
  ∷ at 16 swap-h1-s
  ∷ at 20 swap-h1-s
  ∷ at 19 swap-s1-s
  ∷ at 21 swap-h1-s
  ∷ at 17 (rev C8)
  ∷ at 0 (rev C1)
  ∷ at 23 swap-s1-s
  ∷ at 7 (rev (central 7 (H ↑ • CZ • S ↑ • H ↑ • S ↑ • H • CZ)))
  ∷ at 14 (rev C10)
  ∷ at 13 C5
  ∷ []) E.refl

J-part8 : (₂₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • H ↑ • CZ • S ↑ • H ↑ • S ↑ • H • H ↑ • CZ • S ↑ • H ↑ • H • CZ ≈ H ↑ • CZ • H • H ↑ • CZ • H • H ↑ • CZ
J-part8 = prove
  (ω • ω • ω • ω • ω • ω • ω • H ↑ • CZ • S ↑ • H ↑ • S ↑ • H • H ↑ • CZ • S ↑ • H ↑ • H • CZ)
  (H ↑ • CZ • H • H ↑ • CZ • H • H ↑ • CZ)
  ( at 14 C6
  ∷ at 9 (rev (rise C2))
  ∷ at 14 swap-h-h1
  ∷ at 15 swap-h-s1
  ∷ at 10 (rise C4)
  ∷ at 7 (central 1 (H ↑ • CZ • H ↑))
  ∷ at 0 C1
  ∷ at 2 swap-h1-h
  ∷ at 5 swap-h1-h
  ∷ []) E.refl

J-proof : (₂₊ n) ⊢ CZ • H • H ↑ • CZ • H • H ↑ • CZ • H ≈ H ↑ • CZ • H • H ↑ • CZ • H • H ↑ • CZ
J-proof = (P.trans (P.trans (P.trans J-part1 J-part2) (P.trans J-part3 J-part4)) (P.trans (P.trans J-part5 J-part6) (P.trans J-part7 J-part8)))

J : Law (₂₊ n)
J = pack J-proof

B1-part1 : (₂₊ n) ⊢ CZ • H • H ↑ • CZ • H • S • H ↑ ≈ ω • ω • ω • ω • ω • ω • H ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • S ↑ • H ↑ • S • S • S • S • S • S ↑ • CZ • H ↑ • S ↑ • CZ • H • CZ • H ↑ • H
B1-part1 = prove
  (CZ • H • H ↑ • CZ • H • S • H ↑)
  (ω • ω • ω • ω • ω • ω • H ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • S ↑ • H ↑ • S • S • S • S • S • S ↑ • CZ • H ↑ • S ↑ • CZ • H • CZ • H ↑ • H)
  ( at 1 (rev C2)
  ∷ at 3 swap-h-h1
  ∷ at 4 (rev C5)
  ∷ at 9 swap-s-h1
  ∷ at 5 C11
  ∷ at 0 (central 7 (CZ • H • H • H ↑ • CZ))
  ∷ at 17 U
  ∷ at 7 (central 1 (CZ • H • H • H ↑ • CZ • S • H • S • S ↑ • CZ))
  ∷ at 0 C1
  ∷ at 17 swap-h1-s
  ∷ at 14 C3
  ∷ at 1 C2
  ∷ at 11 swap-h-h1
  ∷ at 10 swap-s-h1
  ∷ at 9 swap-s-h1
  ∷ at 7 C7
  ∷ at 9 swap-h1-s
  ∷ at 8 C7
  ∷ at 10 swap-h1-s
  ∷ at 9 C7
  ∷ at 5 swap-s-s1
  ∷ at 6 C3
  ∷ at 2 C7
  ∷ at 4 swap-h-s1
  ∷ at 3 C6
  ∷ at 1 swap-h1-s
  ∷ at 0 C7
  ∷ at 0 (rev C3)
  ∷ at 0 (rev C1)
  ∷ at 7 (rev (rise C4))
  ∷ at 6 (rev (central 1 (H ↑ • S ↑ • H ↑)))
  ∷ at 9 (rev (rise C4))
  ∷ at 8 (rise C2)
  ∷ at 15 swap-s1-s
  ∷ at 16 swap-s1-s
  ∷ at 17 swap-s1-s
  ∷ at 18 swap-s1-s
  ∷ at 19 swap-s1-s
  ∷ []) E.refl

B1-part2 : (₂₊ n) ⊢ ω • ω • ω • ω • ω • ω • H ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • S ↑ • H ↑ • S • S • S • S • S • S ↑ • CZ • H ↑ • S ↑ • CZ • H • CZ • H ↑ • H ≈ ω • ω • ω • ω • ω • ω • ω • H ↑ • S ↑ • H ↑ • H ↑ • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • CZ • H ↑ • H • CZ • H ↑ • H
B1-part2 = prove
  (ω • ω • ω • ω • ω • ω • H ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • S ↑ • H ↑ • S • S • S • S • S • S ↑ • CZ • H ↑ • S ↑ • CZ • H • CZ • H ↑ • H)
  (ω • ω • ω • ω • ω • ω • ω • H ↑ • S ↑ • H ↑ • H ↑ • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • CZ • H ↑ • H • CZ • H ↑ • H)
  ( at 20 (rev C6)
  ∷ at 19 (rev C7)
  ∷ at 20 swap-s-s1
  ∷ at 21 swap-s-h1
  ∷ at 22 swap-s-s1
  ∷ at 18 (rev C7)
  ∷ at 19 swap-s-s1
  ∷ at 20 swap-s-h1
  ∷ at 21 swap-s-s1
  ∷ at 17 (rev C7)
  ∷ at 14 swap-h1-s
  ∷ at 13 swap-s1-s
  ∷ at 15 swap-h1-s
  ∷ at 18 swap-s-s1
  ∷ at 19 swap-s-h1
  ∷ at 20 swap-s-s1
  ∷ at 11 (rev C8)
  ∷ at 15 (rise U)
  ∷ at 6 (central 1 (H ↑ • S ↑ • S ↑ • H ↑ • S ↑ • CZ • H ↑ • S ↑ • S ↑))
  ∷ at 20 (rise C3)
  ∷ at 13 (rev (rise C3))
  ∷ at 6 (rev (central 1 (H ↑ • S ↑ • S ↑ • H ↑ • S ↑ • CZ • S ↑)))
  ∷ at 13 (rev (rise U))
  ∷ at 18 swap-h1-s
  ∷ at 17 swap-s1-s
  ∷ at 16 swap-s1-s
  ∷ at 15 swap-h1-s
  ∷ at 19 swap-h1-s
  ∷ at 18 swap-s1-s
  ∷ at 20 swap-h1-s
  ∷ at 16 (rev C8)
  ∷ at 0 (rev C1)
  ∷ at 22 swap-s1-s
  ∷ at 7 (rev (central 7 (H ↑ • S ↑ • S ↑ • H ↑ • S ↑ • CZ)))
  ∷ at 13 (rev C10)
  ∷ at 12 C5
  ∷ at 13 C6
  ∷ at 9 (rev (rise C2))
  ∷ []) E.refl

B1-part3 : (₂₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • H ↑ • S ↑ • H ↑ • H ↑ • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • CZ • H ↑ • H • CZ • H ↑ • H ≈ H ↑ • S ↑ • H ↑ • CZ • H • H ↑ • CZ • H • H ↑
B1-part3 = prove
  (ω • ω • ω • ω • ω • ω • ω • H ↑ • S ↑ • H ↑ • H ↑ • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • CZ • H ↑ • H • CZ • H ↑ • H)
  (H ↑ • S ↑ • H ↑ • CZ • H • H ↑ • CZ • H • H ↑)
  ( at 10 (rise C4)
  ∷ at 7 (central 1 (H ↑ • S ↑ • H ↑))
  ∷ at 0 C1
  ∷ at 4 swap-h1-h
  ∷ at 7 swap-h1-h
  ∷ []) E.refl

B1-proof : (₂₊ n) ⊢ CZ • H • H ↑ • CZ • H • S • H ↑ ≈ H ↑ • S ↑ • H ↑ • CZ • H • H ↑ • CZ • H • H ↑
B1-proof = (P.trans B1-part1 (P.trans B1-part2 B1-part3))

B1 : Law (₂₊ n)
B1 = pack B1-proof

B2-proof : (₂₊ n) ⊢ CZ • S ↑ • H ↑ • S ↑ • CZ • H • H ↑ ≈ S ↑ • S • H ↑ • S • S ↑ • S • H ↑ • CZ • H
B2-proof = prove
  (CZ • S ↑ • H ↑ • S ↑ • CZ • H • H ↑)
  (S ↑ • S • H ↑ • S • S ↑ • S • H ↑ • CZ • H)
  ( at 0 C6
  ∷ at 5 swap-h-h1
  ∷ at 3 (rev C6)
  ∷ at 1 C10
  ∷ at 0 (central 7 (S ↑))
  ∷ at 12 C8
  ∷ at 8 (rev (rise C2))
  ∷ at 11 swap-h1-s
  ∷ at 10 swap-s1-s
  ∷ at 9 swap-h1-s
  ∷ at 16 swap-s-s1
  ∷ at 18 swap-s-h1
  ∷ at 17 swap-s-h1
  ∷ at 10 (rise C4)
  ∷ at 7 (central 1 (S ↑ • H ↑ • S))
  ∷ at 0 C1
  ∷ at 1 swap-h1-s
  ∷ at 4 swap-h1-s
  ∷ at 3 swap-s1-s
  ∷ at 5 swap-h1-s
  ∷ []) E.refl

B2 : Law (₂₊ n)
B2 = pack B2-proof

B3-proof : (₂₊ n) ⊢ CZ • S • S ↑ • H • S • S ↑ • S ↑ • H ≈ ω • H • S • S • S ↑ • H • CZ • H • S
B3-proof = prove
  (CZ • S • S ↑ • H • S • S ↑ • S ↑ • H)
  (ω • H • S • S • S ↑ • H • CZ • H • S)
  ( at 6 swap-s1-h
  ∷ at 5 swap-s1-h
  ∷ at 3 U
  ∷ at 0 (central 1 (CZ • S • S ↑))
  ∷ at 3 swap-s1-s
  ∷ at 4 swap-s1-s
  ∷ at 5 swap-s1-s
  ∷ at 2 C3
  ∷ at 6 swap-s-s1
  ∷ at 6 (rev C2)
  ∷ at 2 swap-s1-h
  ∷ at 3 swap-s1-s
  ∷ at 4 swap-s1-s
  ∷ at 5 swap-s1-h
  ∷ at 8 swap-s1-s
  ∷ at 1 C9
  ∷ at 5 swap-s1-h
  ∷ at 8 swap-s1-h
  ∷ at 9 swap-s1-s
  ∷ at 6 (rev C6)
  ∷ at 7 swap-s1-h
  ∷ at 8 swap-s1-s
  ∷ at 9 (rise C3)
  ∷ []) E.refl

B3 : Law (₂₊ n)
B3 = pack B3-proof

K1-proof : (₂₊ n) ⊢ H • CZ • H • S • H • CZ • H ≈ CZ • S • S ↑
K1-proof = prove
  (H • CZ • H • S • H • CZ • H)
  (CZ • S • S ↑)
  ( at 2 U
  ∷ at 0 (central 1 (H • CZ))
  ∷ at 11 (rev C3)
  ∷ at 10 C7
  ∷ at 7 C3
  ∷ at 2 (rev C3)
  ∷ at 5 (rev C7)
  ∷ at 6 C3
  ∷ at 5 C11
  ∷ at 1 (central 7 (H • S • S • S))
  ∷ at 0 C1
  ∷ at 10 C3
  ∷ at 9 C2
  ∷ at 1 C3
  ∷ at 0 C2
  ∷ at 1 (rev C6)
  ∷ at 0 (rev C7)
  ∷ []) E.refl

K1 : Law (₂₊ n)
K1 = pack K1-proof

C12-part1 : (₃₊ n) ⊢ CZ ↑ • CZ ≈ S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑
C12-part1 = prove
  (CZ ↑ • CZ)
  (S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑)
  ( at 1 (rev (rise C2))
  ∷ at 1 (rev (rise (rise C2)))
  ∷ at 2 swap-h2-h1
  ∷ at 3 swap-h2-h1
  ∷ at 4 swap-h2-c
  ∷ at 5 (rev C14)
  ∷ at 6 swap-h1-h2
  ∷ at 4 C5
  ∷ at 2 (rise C2)
  ∷ at 1 (rise (rise C2))
  ∷ at 0 (rise C11)
  ∷ at 6 (rev (central 1 (S ↑ • H ↑ • S ↑ • S ↑ ↑ • CZ ↑ • H ↑ • S ↑ • H ↑)))
  ∷ at 14 (rev (rise C4))
  ∷ at 13 (rise C2)
  ∷ at 10 (rise C9)
  ∷ at 16 (rise C7)
  ∷ at 12 swap-s1-s2
  ∷ at 13 swap-s1-s2
  ∷ at 14 (rise V)
  ∷ at 6 (central 1 (S ↑ • H ↑ • S ↑ • S ↑ ↑ • H ↑ • S ↑ • S ↑ ↑ • S ↑ ↑))
  ∷ at 9 swap-s1-s2
  ∷ at 8 swap-h1-s2
  ∷ at 12 swap-s1-s2
  ∷ at 11 swap-h1-s2
  ∷ at 10 swap-s1-s2
  ∷ at 9 swap-h1-s2
  ∷ at 14 swap-s2-h1
  ∷ at 15 swap-s2-s1
  ∷ at 16 swap-s2-s1
  ∷ at 17 swap-s2-s1
  ∷ at 10 (rise C4)
  ∷ at 7 (central 1 (S ↑ • S ↑ ↑ • S ↑ ↑))
  ∷ at 0 C1
  ∷ at 9 swap-s1-h2
  ∷ at 13 swap-h1-h2
  ∷ at 12 swap-c-h2
  ∷ at 10 (rev (rise C7))
  ∷ at 6 (rev (rise (rise C2)))
  ∷ []) E.refl

C12-part2 : (₃₊ n) ⊢ S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ ≈ ω • ω • ω • ω • ω • ω • ω • ω • S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ • S ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ • H ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑
C12-part2 = prove
  (S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑)
  (ω • ω • ω • ω • ω • ω • ω • ω • S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ • S ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ • H ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑)
  ( at 14 swap-h2-c
  ∷ at 22 swap-h1-h2
  ∷ at 21 swap-c-h2
  ∷ at 13 (rev C6)
  ∷ at 21 swap-h2-c
  ∷ at 14 (rev (rise C2))
  ∷ at 23 swap-c-h2
  ∷ at 21 (rev (rise C5))
  ∷ at 22 (rise C10)
  ∷ at 0 (central 7 (S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ • S ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ ↑))
  ∷ at 6 (rev (central 1 (S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ • S ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑)))
  ∷ at 36 (rev (rise (rise C4)))
  ∷ at 41 swap-s2-c
  ∷ at 40 swap-h2-c
  ∷ at 39 swap-s2-c
  ∷ at 42 swap-s2-h1
  ∷ at 41 swap-h2-h1
  ∷ at 40 swap-s2-h1
  ∷ at 45 swap-h1-h2
  ∷ at 35 (rise (rise C2))
  ∷ at 38 swap-h1-s2
  ∷ at 37 swap-c-s2
  ∷ at 39 swap-h1-h2
  ∷ at 38 swap-c-h2
  ∷ at 32 (rise C8)
  ∷ at 38 (rise C6)
  ∷ at 35 swap-s2-s1
  ∷ at 36 (rise (rise V))
  ∷ at 6 (central 1 (S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ • S ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ • S ↑))
  ∷ at 30 swap-h2-s1
  ∷ at 36 swap-s1-h2
  ∷ at 35 swap-s1-h2
  ∷ at 37 swap-s1-s2
  ∷ at 36 swap-s1-s2
  ∷ at 38 swap-s1-s2
  ∷ at 39 swap-s1-s2
  ∷ at 31 (rise (rise C4))
  ∷ at 7 (central 1 (S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ • S ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ ↑ • S ↑ ↑ • S ↑))
  ∷ []) E.refl

C12-part3 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • ω • S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ • S ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ • H ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ ≈ S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ ↑ • H ↑ • S ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑
C12-part3 = prove
  (ω • ω • ω • ω • ω • ω • ω • ω • S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ • S ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ • H ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑)
  (S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ ↑ • H ↑ • S ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑)
  ( at 0 C1
  ∷ at 22 swap-s2-s1
  ∷ at 23 swap-s2-s1
  ∷ at 26 swap-s2-s1
  ∷ at 21 (rise C7)
  ∷ at 25 swap-s2-s1
  ∷ at 24 swap-s2-s1
  ∷ at 22 (rise C7)
  ∷ at 23 (rise C7)
  ∷ at 24 (rise C6)
  ∷ at 25 (rise C6)
  ∷ at 26 (rise C6)
  ∷ at 30 swap-h2-c
  ∷ at 31 swap-h2-h1
  ∷ at 23 (rev (rise C2))
  ∷ at 25 swap-s1-s2
  ∷ at 24 swap-h1-s2
  ∷ at 26 swap-s1-s2
  ∷ at 25 swap-h1-s2
  ∷ at 27 swap-s1-s2
  ∷ at 26 swap-h1-s2
  ∷ at 19 (rise C9)
  ∷ at 23 swap-s2-h1
  ∷ at 24 (rev (rise C6))
  ∷ at 25 (rise (rise C3))
  ∷ at 21 swap-s1-s2
  ∷ at 18 (rise C2)
  ∷ at 0 (rev C1)
  ∷ at 24 swap-s1-h2
  ∷ at 23 swap-h1-h2
  ∷ at 27 swap-s2-s1
  ∷ at 28 swap-s2-h1
  ∷ at 7 (rev (central 1 (S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑)))
  ∷ at 23 (rev (rise V))
  ∷ at 38 swap-h2-h1
  ∷ at 0 (rev (central 7 (S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑)))
  ∷ at 16 (rev (rise C11))
  ∷ at 23 swap-h1-h2
  ∷ []) E.refl

C12-part4 : (₃₊ n) ⊢ S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ ↑ • H ↑ • S ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ ≈ ω • ω • ω • ω • ω • S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ • H ↑ ↑ • H ↑ ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • H ↑ ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑
C12-part4 = prove
  (S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ ↑ • H ↑ • S ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑)
  (ω • ω • ω • ω • ω • S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ • H ↑ ↑ • H ↑ ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • H ↑ ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑)
  ( at 22 swap-c-h2
  ∷ at 18 (rise C5)
  ∷ at 25 swap-h1-h2
  ∷ at 23 (rev (rise C6))
  ∷ at 5 (rev C5)
  ∷ at 26 (rev (rise C2))
  ∷ at 28 (rev (rise (rise C2)))
  ∷ at 27 swap-h1-h2
  ∷ at 28 swap-h1-h2
  ∷ at 31 swap-h2-h1
  ∷ at 30 swap-s2-h1
  ∷ at 28 (rev (rise C5))
  ∷ at 6 swap-c-s2
  ∷ at 7 swap-c-h2
  ∷ at 9 swap-h2-h1
  ∷ at 22 swap-h2-c
  ∷ at 23 swap-h2-h1
  ∷ at 30 swap-h2-h1
  ∷ at 8 C14
  ∷ at 10 swap-h2-h1
  ∷ at 9 (rise C2)
  ∷ at 0 (rev C1)
  ∷ at 7 (rev (central 1 (S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • CZ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑)))
  ∷ at 19 (rev (rise (rise C4)))
  ∷ at 18 (rise (rise C2))
  ∷ at 15 (rise C8)
  ∷ at 21 (rise C6)
  ∷ at 24 (rev (rise C6))
  ∷ at 22 (rise C10)
  ∷ at 7 (central 7 (S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • CZ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ ↑ • S ↑ • H ↑ ↑ • S ↑ ↑))
  ∷ at 0 C1
  ∷ at 11 swap-c-s2
  ∷ at 5 (rev (central 1 (S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑)))
  ∷ at 11 (rev (rise (rise C4)))
  ∷ at 20 swap-s2-s1
  ∷ at 27 swap-h2-s1
  ∷ at 26 swap-s2-s1
  ∷ at 25 swap-s2-s1
  ∷ []) E.refl

C12-part5 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ • H ↑ ↑ • H ↑ ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • H ↑ ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ ≈ S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ • S ↑ • S ↑ ↑ • S ↑ • S ↑ ↑ • S ↑ • ω • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ • S ↑ • CZ ↑
C12-part5 = prove
  (ω • ω • ω • ω • ω • S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ • H ↑ ↑ • H ↑ ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • H ↑ ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑)
  (S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ • S ↑ • S ↑ ↑ • S ↑ • S ↑ ↑ • S ↑ • ω • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ • S ↑ • CZ ↑)
  ( at 24 swap-h2-s1
  ∷ at 18 (rise (rise C2))
  ∷ at 16 swap-s2-c
  ∷ at 15 swap-h2-c
  ∷ at 17 swap-s2-s1
  ∷ at 16 swap-h2-s1
  ∷ at 22 swap-s1-h2
  ∷ at 21 swap-s1-h2
  ∷ at 23 swap-s1-s2
  ∷ at 24 swap-s1-s2
  ∷ at 4 (rev (central 1 (S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ • S ↑)))
  ∷ at 16 (rev (rise (rise V)))
  ∷ at 18 swap-s2-s1
  ∷ at 17 swap-h2-s1
  ∷ at 22 swap-s1-h2
  ∷ at 3 (rev (central 1 (S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ • S ↑ • S ↑ ↑ • S ↑)))
  ∷ at 17 (rev (rise (rise V)))
  ∷ at 12 swap-s2-c
  ∷ at 11 swap-h2-c
  ∷ at 13 swap-s2-s1
  ∷ at 12 swap-h2-s1
  ∷ at 16 swap-s1-s2
  ∷ at 17 swap-s1-h2
  ∷ at 20 swap-s1-s2
  ∷ at 2 (rev (central 1 (S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ • S ↑)))
  ∷ at 12 (rev (rise (rise V)))
  ∷ at 19 (rise C8)
  ∷ at 14 swap-s2-s1
  ∷ at 13 swap-h2-s1
  ∷ at 18 swap-s1-h2
  ∷ at 21 swap-s1-s2
  ∷ at 1 (rev (central 1 (S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ • S ↑ • S ↑ ↑ • S ↑)))
  ∷ at 13 (rev (rise (rise V)))
  ∷ at 15 swap-s2-s1
  ∷ at 14 swap-h2-s1
  ∷ at 20 swap-s1-h2
  ∷ at 19 swap-s1-h2
  ∷ at 0 (rev (central 1 (S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ • S ↑ • S ↑ ↑ • S ↑ • S ↑ ↑ • S ↑)))
  ∷ []) E.refl

C12-part6 : (₃₊ n) ⊢ S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ • S ↑ • S ↑ ↑ • S ↑ • S ↑ ↑ • S ↑ • ω • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ • S ↑ • CZ ↑ ≈ CZ • CZ ↑
C12-part6 = prove
  (S ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ • S ↑ • S ↑ ↑ • S ↑ • S ↑ ↑ • S ↑ • ω • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ • S ↑ • CZ ↑)
  (CZ • CZ ↑)
  ( at 14 (rev (rise (rise V)))
  ∷ at 7 swap-s2-c
  ∷ at 9 swap-s1-s2
  ∷ at 11 swap-s1-s2
  ∷ at 10 swap-s1-s2
  ∷ at 13 swap-s1-s2
  ∷ at 12 swap-s1-s2
  ∷ at 11 swap-s1-s2
  ∷ at 8 (rise (rise C3))
  ∷ at 12 swap-s2-s1
  ∷ at 11 swap-h2-s1
  ∷ at 13 swap-s2-s1
  ∷ at 12 swap-h2-s1
  ∷ at 8 (rise C3)
  ∷ at 7 C6
  ∷ at 6 swap-h2-s1
  ∷ at 7 swap-h2-c
  ∷ at 8 (rise (rise C2))
  ∷ at 4 swap-s1-s2
  ∷ at 3 swap-s1-s2
  ∷ at 7 swap-c-s2
  ∷ at 6 swap-s1-s2
  ∷ at 5 swap-s1-s2
  ∷ at 4 swap-s1-s2
  ∷ at 1 (rise (rise C3))
  ∷ at 0 (rise C3)
  ∷ []) E.refl

C12-proof : (₃₊ n) ⊢ CZ ↑ • CZ ≈ CZ • CZ ↑
C12-proof = (P.trans (P.trans C12-part1 (P.trans C12-part2 C12-part3)) (P.trans C12-part4 (P.trans C12-part5 C12-part6)))

C12 : Law (₃₊ n)
C12 = pack C12-proof

C15-part1 : (₃₊ n) ⊢ CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ ≈ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • H ↑ • S ↑ • H ↑ • S ↑ • CZ • H • H • H ↑ • CZ • S ↑ • S • H • S • CZ • CZ ↑ • S • H ↑ • S • S • H • S • S • S • S • CZ • H • H ↑ • CZ
C15-part1 = prove
  (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ)
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • H ↑ • S ↑ • H ↑ • S ↑ • CZ • H • H • H ↑ • CZ • S ↑ • S • H • S • CZ • CZ ↑ • S • H ↑ • S • S • H • S • S • S • S • CZ • H • H ↑ • CZ)
  ( at 11 swap-h-h1
  ∷ at 14 swap-c1-h
  ∷ at 12 (rev C5)
  ∷ at 16 swap-h-c1
  ∷ at 20 swap-h-h1
  ∷ at 10 C10
  ∷ at 0 (central 7 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • H ↑))
  ∷ at 31 swap-h1-h
  ∷ at 27 (rev C3)
  ∷ at 30 swap-s-c1
  ∷ at 29 swap-s-c1
  ∷ at 28 swap-s-c1
  ∷ at 32 swap-h-h1
  ∷ at 31 swap-s-h1
  ∷ at 30 swap-s-h1
  ∷ at 29 swap-s-h1
  ∷ at 26 C7
  ∷ at 29 swap-h1-s
  ∷ at 28 swap-c1-s
  ∷ at 23 (rev C6)
  ∷ at 19 swap-s-s1
  ∷ at 24 swap-s1-h
  ∷ at 30 swap-h1-s
  ∷ at 29 swap-c1-s
  ∷ at 20 (rev C7)
  ∷ at 21 swap-s-h1
  ∷ at 31 swap-h1-s
  ∷ at 30 swap-c1-s
  ∷ at 22 (rev C7)
  ∷ at 24 swap-h-s1
  ∷ at 23 swap-s-s1
  ∷ at 21 (rev C2)
  ∷ at 36 (rev C3)
  ∷ at 32 swap-s-c1
  ∷ at 31 swap-s-c1
  ∷ at 30 swap-s-c1
  ∷ at 33 swap-s-h1
  ∷ at 32 swap-s-h1
  ∷ []) E.refl

C15-part2 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • H ↑ • S ↑ • H ↑ • S ↑ • CZ • H • H • H ↑ • CZ • S ↑ • S • H • S • CZ • CZ ↑ • S • H ↑ • S • S • H • S • S • S • S • CZ • H • H ↑ • CZ ≈ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • H ↑ • S ↑ • H ↑ • S ↑ • CZ • H • H • H ↑ • CZ ↑ • CZ • S • H • S ↑ • S • CZ • H ↑ • S • S • S • H • CZ • H • H ↑ • CZ
C15-part2 = prove
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • H ↑ • S ↑ • H ↑ • S ↑ • CZ • H • H • H ↑ • CZ • S ↑ • S • H • S • CZ • CZ ↑ • S • H ↑ • S • S • H • S • S • S • S • CZ • H • H ↑ • CZ)
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • H ↑ • S ↑ • H ↑ • S ↑ • CZ • H • H • H ↑ • CZ ↑ • CZ • S • H • S ↑ • S • CZ • H ↑ • S • S • S • H • CZ • H • H ↑ • CZ)
  ( at 31 swap-s-h1
  ∷ at 41 swap-h-h1
  ∷ at 6 (rev (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • H ↑ • S ↑ • H ↑ • S ↑ • CZ • H • H • H ↑ • CZ • S ↑ • S • H • S • CZ • CZ ↑ • H ↑)))
  ∷ at 31 (rev U)
  ∷ at 0 (rev C1)
  ∷ at 32 swap-s1-s
  ∷ at 33 swap-s1-h
  ∷ at 34 swap-s1-s
  ∷ at 38 swap-h1-h
  ∷ at 37 swap-c1-h
  ∷ at 39 swap-h1-s
  ∷ at 38 swap-c1-s
  ∷ at 40 swap-h1-h
  ∷ at 7 (rev (central 7 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • H ↑ • S ↑ • H ↑ • S ↑ • CZ • H • H • H ↑ • CZ)))
  ∷ at 25 (rev C11)
  ∷ at 28 swap-c1-h
  ∷ at 24 C5
  ∷ at 23 swap-h1-h
  ∷ at 21 C2
  ∷ at 24 swap-h-c1
  ∷ at 23 (rev C12)
  ∷ at 21 (rev C2)
  ∷ at 23 swap-h-h1
  ∷ at 24 swap-h-c1
  ∷ at 25 (rev C5)
  ∷ at 26 C11
  ∷ at 7 (central 7 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • H ↑ • S ↑ • H ↑ • S ↑ • CZ • H • H • H ↑ • CZ ↑ • CZ))
  ∷ at 0 C1
  ∷ at 36 swap-h1-h
  ∷ at 30 U
  ∷ at 6 (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • H ↑ • S ↑ • H ↑ • S ↑ • CZ • H • H • H ↑ • CZ ↑ • CZ • S • H • S • S ↑ • CZ))
  ∷ at 38 swap-h1-s
  ∷ at 35 C3
  ∷ at 28 swap-s-s1
  ∷ at 34 swap-h-h1
  ∷ at 33 swap-s-h1
  ∷ at 32 swap-s-h1
  ∷ at 31 swap-s-h1
  ∷ []) E.refl

C15-part3 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • H ↑ • S ↑ • H ↑ • S ↑ • CZ • H • H • H ↑ • CZ ↑ • CZ • S • H • S ↑ • S • CZ • H ↑ • S • S • S • H • CZ • H • H ↑ • CZ ≈ CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • CZ • S ↑ • H ↑ • CZ ↑ • S ↑ • H ↑ • S • H • CZ • H ↑ • H • CZ • H ↑
C15-part3 = prove
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • H ↑ • S ↑ • H ↑ • S ↑ • CZ • H • H • H ↑ • CZ ↑ • CZ • S • H • S ↑ • S • CZ • H ↑ • S • S • S • H • CZ • H • H ↑ • CZ)
  (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • CZ • S ↑ • H ↑ • CZ ↑ • S ↑ • H ↑ • S • H • CZ • H ↑ • H • CZ • H ↑)
  ( at 29 (rev C7)
  ∷ at 30 swap-s-h1
  ∷ at 31 C3
  ∷ at 30 swap-h1-h
  ∷ at 25 C7
  ∷ at 27 swap-h-s1
  ∷ at 26 C6
  ∷ at 22 swap-h-h1
  ∷ at 25 swap-s-s1
  ∷ at 19 (rev C6)
  ∷ at 27 (rev C2)
  ∷ at 26 (rev (rise C2))
  ∷ at 27 swap-h1-s
  ∷ at 28 swap-h1-h
  ∷ at 29 swap-h1-h
  ∷ at 29 (rev C5)
  ∷ at 30 (rev C2)
  ∷ at 30 (rev (rise C2))
  ∷ at 31 swap-h1-h
  ∷ at 32 swap-h1-h
  ∷ at 43 swap-h-h1
  ∷ at 32 (rev C5)
  ∷ at 45 swap-h1-h
  ∷ at 33 J
  ∷ at 40 C5
  ∷ at 40 swap-h-h1
  ∷ at 39 (rise C2)
  ∷ at 38 C2
  ∷ at 37 C5
  ∷ at 37 swap-h-h1
  ∷ at 36 (rise C2)
  ∷ at 35 C2
  ∷ at 34 C5
  ∷ at 22 swap-h1-h
  ∷ at 21 C2
  ∷ at 16 (rise U)
  ∷ at 7 (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H))
  ∷ at 0 C1
  ∷ []) E.refl

C15-part4 : (₃₊ n) ⊢ CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • CZ • S ↑ • H ↑ • CZ ↑ • S ↑ • H ↑ • S • H • CZ • H ↑ • H • CZ • H ↑ ≈ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H • S ↑ • S ↑ • S ↑ • H ↑ • CZ ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ • CZ ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • S ↑ • CZ ↑ • S • H • CZ • H ↑ • H • CZ • H ↑
C15-part4 = prove
  (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • CZ • S ↑ • H ↑ • CZ ↑ • S ↑ • H ↑ • S • H • CZ • H ↑ • H • CZ • H ↑)
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H • S ↑ • S ↑ • S ↑ • H ↑ • CZ ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ • CZ ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • S ↑ • CZ ↑ • S • H • CZ • H ↑ • H • CZ • H ↑)
  ( at 16 C6
  ∷ at 13 (rise C3)
  ∷ at 8 (rev (rise (rise C2)))
  ∷ at 9 swap-h2-h
  ∷ at 10 swap-h2-s1
  ∷ at 11 swap-h2-s1
  ∷ at 12 swap-h2-s1
  ∷ at 13 swap-h2-h1
  ∷ at 14 swap-h2-c
  ∷ at 15 swap-h2-h1
  ∷ at 14 (rev (rise C5))
  ∷ at 15 C12
  ∷ at 18 (rev (rise C3))
  ∷ at 21 swap-s1-h2
  ∷ at 20 swap-s1-h2
  ∷ at 20 (rev (rise C2))
  ∷ at 16 (rise C9)
  ∷ at 23 (rev (rise C3))
  ∷ at 34 (rev (rise C5))
  ∷ at 31 (rise C7)
  ∷ at 32 (rise C11)
  ∷ at 0 (central 7 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H • S ↑ • S ↑ • S ↑ • H ↑ • CZ ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ • CZ ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • H ↑ ↑ • S ↑ • S ↑ • S ↑))
  ∷ at 35 swap-h2-s1
  ∷ at 36 swap-h2-s1
  ∷ at 37 swap-h2-s1
  ∷ at 6 (rev (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H • S ↑ • S ↑ • S ↑ • H ↑ • CZ ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ • CZ ↑ • S ↑)))
  ∷ at 30 (rev (rise U))
  ∷ at 33 swap-h2-s1
  ∷ at 34 swap-h2-h1
  ∷ at 35 swap-h2-s1
  ∷ at 30 (rise C4)
  ∷ at 6 (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H • S ↑ • S ↑ • S ↑ • H ↑ • CZ ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ • CZ ↑ • S ↑))
  ∷ at 34 (rev (rise (rise C2)))
  ∷ at 27 swap-s2-h1
  ∷ at 30 swap-s1-h2
  ∷ at 28 (rev (rise C6))
  ∷ at 30 swap-h2-s1
  ∷ at 29 swap-s2-s1
  ∷ []) E.refl

C15-part5 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H • S ↑ • S ↑ • S ↑ • H ↑ • CZ ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ • CZ ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • S ↑ • CZ ↑ • S • H • CZ • H ↑ • H • CZ • H ↑ ≈ CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H • S ↑ • S ↑ • S ↑ • H ↑ • H ↑ • S ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ • S • S • S ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • CZ • S ↑ ↑ • S • H ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ • CZ ↑ • H • CZ • H ↑ • H • CZ • H ↑
C15-part5 = prove
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H • S ↑ • S ↑ • S ↑ • H ↑ • CZ ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ • CZ ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • S ↑ • CZ ↑ • S • H • CZ • H ↑ • H • CZ • H ↑)
  (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H • S ↑ • S ↑ • S ↑ • H ↑ • H ↑ • S ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ • S • S • S ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • CZ • S ↑ ↑ • S • H ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ • CZ ↑ • H • CZ • H ↑ • H • CZ • H ↑)
  ( at 28 (rise C7)
  ∷ at 35 swap-h2-h1
  ∷ at 34 swap-h2-h1
  ∷ at 29 (rise B2)
  ∷ at 28 swap-s1-s2
  ∷ at 31 swap-h2-s1
  ∷ at 33 swap-s2-s1
  ∷ at 32 swap-h2-s1
  ∷ at 29 (rise C3)
  ∷ at 26 swap-s2-h1
  ∷ at 22 C8
  ∷ at 31 (rise (rise U))
  ∷ at 7 (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H • S ↑ • S ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ • S • S ↑ • S • H ↑ • CZ • S ↑ ↑ • S ↑ ↑))
  ∷ at 0 C1
  ∷ at 35 swap-c1-s
  ∷ at 34 swap-s1-s
  ∷ at 33 swap-h2-s
  ∷ at 32 swap-h1-s
  ∷ at 31 swap-c1-s
  ∷ at 30 swap-s2-s
  ∷ at 29 swap-s2-s
  ∷ at 28 swap-s2-s
  ∷ at 23 (rise (rise C3))
  ∷ at 24 swap-s-s2
  ∷ at 25 swap-s-s2
  ∷ at 26 (rev (rise (rise C2)))
  ∷ at 17 swap-s-s1
  ∷ at 19 swap-s-h1
  ∷ at 18 swap-s-h1
  ∷ at 14 (rise C9)
  ∷ at 20 swap-c1-s
  ∷ at 21 swap-c1-s
  ∷ at 23 swap-c-s2
  ∷ at 29 swap-h2-s
  ∷ at 28 swap-h2-s
  ∷ at 22 (rise C6)
  ∷ at 24 swap-c-h2
  ∷ at 25 swap-c-s2
  ∷ []) E.refl

C15-part6 : (₃₊ n) ⊢ CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H • S ↑ • S ↑ • S ↑ • H ↑ • H ↑ • S ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ • S • S • S ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • CZ • S ↑ ↑ • S • H ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ • CZ ↑ • H • CZ • H ↑ • H • CZ • H ↑ ≈ ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • S ↑ • S ↑ • S ↑ • H ↑ • H ↑ • S ↑ • S ↑ • H ↑ • S • S • S ↑ ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ • CZ ↑ • CZ • H ↑ ↑ • S ↑ ↑ • S • CZ ↑ • H ↑ ↑ • H ↑ • S ↑ • CZ ↑ • H • CZ • H ↑ • H • CZ • H ↑
C15-part6 = prove
  (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H • S ↑ • S ↑ • S ↑ • H ↑ • H ↑ • S ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ • S • S • S ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • CZ • S ↑ ↑ • S • H ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ • CZ ↑ • H • CZ • H ↑ • H • CZ • H ↑)
  (ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • S ↑ • S ↑ • S ↑ • H ↑ • H ↑ • S ↑ • S ↑ • H ↑ • S • S • S ↑ ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ • CZ ↑ • CZ • H ↑ ↑ • S ↑ ↑ • S • CZ ↑ • H ↑ ↑ • H ↑ • S ↑ • CZ ↑ • H • CZ • H ↑ • H • CZ • H ↑)
  ( at 26 swap-c-s2
  ∷ at 28 swap-s-h2
  ∷ at 27 swap-c-h2
  ∷ at 29 swap-s-h2
  ∷ at 30 swap-s-s2
  ∷ at 33 swap-h1-h2
  ∷ at 23 (rise C8)
  ∷ at 0 (rev C1)
  ∷ at 16 swap-h2-h
  ∷ at 17 swap-h2-s1
  ∷ at 18 swap-h2-s1
  ∷ at 19 swap-h2-s1
  ∷ at 20 swap-h2-h1
  ∷ at 21 swap-h2-h1
  ∷ at 22 swap-h2-s1
  ∷ at 23 swap-h2-s1
  ∷ at 26 swap-s2-h1
  ∷ at 25 swap-s2-h1
  ∷ at 24 swap-h2-h1
  ∷ at 27 swap-s2-s
  ∷ at 26 swap-s2-s
  ∷ at 25 swap-h2-s
  ∷ at 28 swap-s2-s
  ∷ at 27 swap-s2-s
  ∷ at 26 swap-h2-s
  ∷ at 32 swap-s2-s1
  ∷ at 34 swap-s2-s1
  ∷ at 33 swap-s2-s1
  ∷ at 7 (rev (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • S ↑ • S ↑ • S ↑ • H ↑ • H ↑ • S ↑ • S ↑ • H ↑ • S • S)))
  ∷ at 26 (rev (rise (rise V)))
  ∷ at 28 swap-s2-s1
  ∷ at 27 swap-h2-s1
  ∷ at 30 swap-s1-s2
  ∷ at 31 swap-s1-s2
  ∷ at 32 swap-s1-h2
  ∷ at 6 (rev (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • S ↑ • S ↑ • S ↑ • H ↑ • H ↑ • S ↑ • S ↑ • H ↑ • S • S • S ↑ ↑ • S ↑)))
  ∷ at 27 (rev (rise (rise V)))
  ∷ at 0 (rev C1)
  ∷ []) E.refl

C15-part7 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • S ↑ • S ↑ • S ↑ • H ↑ • H ↑ • S ↑ • S ↑ • H ↑ • S • S • S ↑ ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ • CZ ↑ • CZ • H ↑ ↑ • S ↑ ↑ • S • CZ ↑ • H ↑ ↑ • H ↑ • S ↑ • CZ ↑ • H • CZ • H ↑ • H • CZ • H ↑ ≈ ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • S ↑ ↑ • CZ ↑ • H ↑ • S ↑ • S ↑ • S • S • S ↑ ↑ • H ↑ ↑ • CZ ↑ • CZ • CZ ↑ • H ↑ • S • H ↑ ↑ • CZ ↑ • S ↑ • H • CZ • H ↑ • H • CZ • H ↑
C15-part7 = prove
  (ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • S ↑ • S ↑ • S ↑ • H ↑ • H ↑ • S ↑ • S ↑ • H ↑ • S • S • S ↑ ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ • CZ ↑ • CZ • H ↑ ↑ • S ↑ ↑ • S • CZ ↑ • H ↑ ↑ • H ↑ • S ↑ • CZ ↑ • H • CZ • H ↑ • H • CZ • H ↑)
  (ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • S ↑ ↑ • CZ ↑ • H ↑ • S ↑ • S ↑ • S • S • S ↑ ↑ • H ↑ ↑ • CZ ↑ • CZ • CZ ↑ • H ↑ • S • H ↑ ↑ • CZ ↑ • S ↑ • H • CZ • H ↑ • H • CZ • H ↑)
  ( at 37 swap-s2-s1
  ∷ at 40 swap-c-h2
  ∷ at 41 swap-c-s2
  ∷ at 43 swap-s-c1
  ∷ at 45 swap-h2-h1
  ∷ at 44 swap-s-h1
  ∷ at 46 swap-h2-s1
  ∷ at 45 swap-s-s1
  ∷ at 7 (rev (central 7 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • S ↑ • S ↑ • S ↑ • H ↑ • H ↑ • S ↑ • S ↑ • H ↑ • S • S • S ↑ ↑ • S ↑)))
  ∷ at 28 (rev (rise C10))
  ∷ at 26 swap-s2-s1
  ∷ at 25 swap-s-s1
  ∷ at 24 swap-s-s1
  ∷ at 19 (rise C2)
  ∷ at 16 (rise C3)
  ∷ at 18 swap-s1-s
  ∷ at 19 swap-s1-s
  ∷ at 20 swap-s1-s2
  ∷ at 21 (rev (rise C7))
  ∷ at 20 (rev (rise C6))
  ∷ at 15 swap-h-s1
  ∷ at 19 swap-s-c1
  ∷ at 18 swap-s-c1
  ∷ at 21 swap-s2-s1
  ∷ at 20 swap-s-s1
  ∷ at 19 swap-s-s1
  ∷ at 14 (rise C7)
  ∷ at 15 swap-c1-h
  ∷ at 16 (rise C11)
  ∷ at 7 (central 7 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H))
  ∷ at 0 C1
  ∷ at 32 swap-s-h2
  ∷ at 31 swap-s1-h2
  ∷ at 33 swap-s-c1
  ∷ at 32 (rev (rise C7))
  ∷ at 33 swap-s1-s
  ∷ at 32 swap-c1-s
  ∷ at 31 swap-h2-s
  ∷ []) E.refl

C15-part8 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • S ↑ ↑ • CZ ↑ • H ↑ • S ↑ • S ↑ • S • S • S ↑ ↑ • H ↑ ↑ • CZ ↑ • CZ • CZ ↑ • H ↑ • S • H ↑ ↑ • CZ ↑ • S ↑ • H • CZ • H ↑ • H • CZ • H ↑ ≈ ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S • S • S • H ↑ ↑ • CZ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • H ↑ • S ↑ • CZ • H • H ↑ • CZ • H ↑
C15-part8 = prove
  (ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • S ↑ ↑ • CZ ↑ • H ↑ • S ↑ • S ↑ • S • S • S ↑ ↑ • H ↑ ↑ • CZ ↑ • CZ • CZ ↑ • H ↑ • S • H ↑ ↑ • CZ ↑ • S ↑ • H • CZ • H ↑ • H • CZ • H ↑)
  (ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S • S • S • H ↑ ↑ • CZ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • H ↑ • S ↑ • CZ • H • H ↑ • CZ • H ↑)
  ( at 30 swap-h1-s
  ∷ at 29 swap-c1-s
  ∷ at 34 swap-s1-h
  ∷ at 33 swap-c1-h
  ∷ at 32 swap-h2-h
  ∷ at 31 swap-h1-h
  ∷ at 28 C7
  ∷ at 24 swap-s-s2
  ∷ at 23 swap-s-s2
  ∷ at 18 (rev (rise C6))
  ∷ at 19 swap-s2-h1
  ∷ at 20 swap-s2-s1
  ∷ at 21 swap-s2-s1
  ∷ at 19 (rev (rise (rise C2)))
  ∷ at 20 swap-h2-h1
  ∷ at 23 swap-s1-s2
  ∷ at 22 swap-s1-s2
  ∷ at 24 swap-s1-s2
  ∷ at 27 swap-s-h2
  ∷ at 26 swap-s-h2
  ∷ at 28 swap-s-c1
  ∷ at 27 swap-s-c1
  ∷ at 21 (rev (rise C8))
  ∷ at 24 (rev (rise (rise C2)))
  ∷ at 39 swap-h1-h
  ∷ at 37 (rev (rise C2))
  ∷ at 37 (rev (rise (rise C2)))
  ∷ at 27 swap-h2-s
  ∷ at 26 swap-s2-s
  ∷ at 25 swap-h2-s
  ∷ at 28 swap-h2-s
  ∷ at 27 swap-s2-s
  ∷ at 26 swap-h2-s
  ∷ at 29 swap-h2-s
  ∷ at 28 swap-s2-s
  ∷ at 27 swap-h2-s
  ∷ at 30 swap-h2-c
  ∷ at 29 swap-s2-c
  ∷ []) E.refl

C15-part9 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S • S • S • H ↑ ↑ • CZ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • H ↑ • S ↑ • CZ • H • H ↑ • CZ • H ↑ ≈ ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S • S • S • CZ • H • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ • S • S • ω • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S • CZ • H • CZ • H ↑
C15-part9 = prove
  (ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S • S • S • H ↑ ↑ • CZ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • H ↑ • S ↑ • CZ • H • H ↑ • CZ • H ↑)
  (ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S • S • S • CZ • H • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ • S • S • ω • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S • CZ • H • CZ • H ↑)
  ( at 28 swap-h2-c
  ∷ at 32 swap-c1-h
  ∷ at 31 swap-h2-h
  ∷ at 30 swap-s2-h
  ∷ at 29 swap-h2-h
  ∷ at 38 swap-h2-h1
  ∷ at 37 swap-h2-h1
  ∷ at 39 swap-h2-h1
  ∷ at 40 swap-h2-s1
  ∷ at 30 (rev (rise B1))
  ∷ at 35 swap-s1-h2
  ∷ at 34 swap-h1-h2
  ∷ at 38 swap-s1-h2
  ∷ at 37 swap-h1-h2
  ∷ at 36 swap-s1-h2
  ∷ at 35 swap-h1-h2
  ∷ at 30 (rev C14)
  ∷ at 50 (rise C5)
  ∷ at 50 swap-h1-h2
  ∷ at 54 swap-h2-h1
  ∷ at 49 (rise (rise C2))
  ∷ at 51 swap-h2-h1
  ∷ at 53 swap-h2-s1
  ∷ at 52 swap-h2-s1
  ∷ at 54 swap-h2-h1
  ∷ at 53 swap-h2-h1
  ∷ at 55 swap-h2-s1
  ∷ at 54 swap-h2-s1
  ∷ at 48 (rise C2)
  ∷ at 47 (rise C5)
  ∷ at 51 (rise (rise C2))
  ∷ at 45 swap-h1-h2
  ∷ at 46 (rise C2)
  ∷ at 44 swap-c-h2
  ∷ at 45 B2
  ∷ at 47 swap-h1-s
  ∷ at 50 swap-s-h1
  ∷ at 48 (rise U)
  ∷ []) E.refl

C15-part10 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S • S • S • CZ • H • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ • S • S • ω • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S • CZ • H • CZ • H ↑ ≈ ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S • S • S • CZ • H • CZ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H ↑ • H • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • S • CZ • H • H ↑ • S
C15-part10 = prove
  (ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S • S • S • CZ • H • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ • S • S • ω • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S • CZ • H • CZ • H ↑)
  (ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S • S • S • CZ • H • CZ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H ↑ • H • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • S • CZ • H • H ↑ • S)
  ( at 6 (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S • S • S • CZ • H • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ • S • S))
  ∷ at 57 C11
  ∷ at 7 (central 7 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S • S • S • CZ • H • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ • S • S • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S))
  ∷ at 0 C1
  ∷ at 58 swap-s-s1
  ∷ at 57 swap-h-s1
  ∷ at 56 swap-s-s1
  ∷ at 55 swap-s-s1
  ∷ at 52 (rise C3)
  ∷ at 45 swap-s1-s
  ∷ at 46 swap-s1-s
  ∷ at 47 (rise C3)
  ∷ at 46 swap-s-h1
  ∷ at 45 swap-s-h1
  ∷ at 54 swap-s-h1
  ∷ at 46 C3
  ∷ at 31 swap-h1-h2
  ∷ at 30 swap-c-h2
  ∷ at 29 swap-h-h2
  ∷ at 28 swap-c-h2
  ∷ at 27 swap-s-h2
  ∷ at 26 swap-s-h2
  ∷ at 25 swap-s-h2
  ∷ at 24 (rise (rise C2))
  ∷ at 5 (rev (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑)))
  ∷ at 15 (rev (rise C4))
  ∷ at 17 (rise U)
  ∷ at 5 (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑))
  ∷ at 7 (rev (rise (rise C3)))
  ∷ at 46 swap-h1-h2
  ∷ at 50 swap-h1-h2
  ∷ at 49 swap-c-h2
  ∷ at 57 swap-h1-h
  ∷ at 56 swap-h2-h
  ∷ at 55 swap-c1-h
  ∷ at 54 swap-h2-h
  ∷ at 53 swap-h1-h
  ∷ at 52 swap-c1-h
  ∷ []) E.refl

C15-part11 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S • S • S • CZ • H • CZ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H ↑ • H • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • S • CZ • H • H ↑ • S ≈ ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ ↑ • CZ ↑ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S • S • S • S • H • S • CZ • H • S • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S • CZ • H • H ↑ • S
C15-part11 = prove
  (ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S • S • S • CZ • H • CZ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H ↑ • H • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • S • CZ • H • H ↑ • S)
  (ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ ↑ • CZ ↑ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S • S • S • S • H • S • CZ • H • S • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S • CZ • H • H ↑ • S)
  ( at 51 swap-h1-h
  ∷ at 57 swap-h2-h1
  ∷ at 41 C11
  ∷ at 6 (central 7 (CZ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S • S • S))
  ∷ at 0 C1
  ∷ at 42 swap-s-s1
  ∷ at 41 swap-h-s1
  ∷ at 40 swap-s-s1
  ∷ at 39 swap-s-s1
  ∷ at 38 swap-s-s1
  ∷ at 37 swap-s-s1
  ∷ at 36 swap-s2-s1
  ∷ at 35 swap-h2-s1
  ∷ at 34 (rise C7)
  ∷ at 0 (rev C1)
  ∷ at 17 swap-s2-h
  ∷ at 18 swap-s2-h1
  ∷ at 19 swap-s2-c
  ∷ at 20 swap-s2-h
  ∷ at 21 swap-s2-h1
  ∷ at 22 swap-s2-c
  ∷ at 23 swap-s2-s1
  ∷ at 24 swap-s2-h
  ∷ at 25 swap-s2-s1
  ∷ at 26 swap-s2-h1
  ∷ at 27 swap-s2-s1
  ∷ at 28 swap-s2-s1
  ∷ at 29 swap-s2-s1
  ∷ at 30 swap-s2-s1
  ∷ at 31 swap-s2-h1
  ∷ at 32 swap-s2-s1
  ∷ at 33 swap-s2-s1
  ∷ at 34 swap-s2-s1
  ∷ at 35 swap-s2-s1
  ∷ at 36 swap-s2-h1
  ∷ at 37 swap-s2-s1
  ∷ at 40 swap-h2-h1
  ∷ at 41 swap-h2-s1
  ∷ []) E.refl

C15-part12 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ ↑ • CZ ↑ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S • S • S • S • H • S • CZ • H • S • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S • CZ • H • H ↑ • S ≈ ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ ↑ • CZ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S • S • S • S • H • S • CZ • H • S • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S • CZ • H • H ↑ • S
C15-part12 = prove
  (ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ ↑ • CZ ↑ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S • S • S • S • H • S • CZ • H • S • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S • CZ • H • H ↑ • S)
  (ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ ↑ • CZ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S • S • S • S • H • S • CZ • H • S • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S • CZ • H • H ↑ • S)
  ( at 6 (rev (central 7 (CZ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S ↑)))
  ∷ at 28 (rev (rise C11))
  ∷ at 5 (rev (central 1 (CZ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑)))
  ∷ at 20 (rev (rise U))
  ∷ at 26 (rev (rise C3))
  ∷ at 8 swap-s2-h
  ∷ at 9 swap-s2-h1
  ∷ at 10 swap-s2-c
  ∷ at 11 swap-s2-h
  ∷ at 12 swap-s2-h1
  ∷ at 13 swap-s2-c
  ∷ at 14 swap-s2-s1
  ∷ at 15 swap-s2-h
  ∷ at 16 swap-s2-s1
  ∷ at 17 swap-s2-h1
  ∷ at 18 swap-s2-s1
  ∷ at 19 swap-s2-h1
  ∷ at 20 swap-s2-s1
  ∷ at 21 swap-s2-h1
  ∷ at 22 (rev (rise C6))
  ∷ at 23 swap-s2-h1
  ∷ at 24 (rev (rise C6))
  ∷ at 7 swap-s2-h
  ∷ at 8 swap-s2-h1
  ∷ at 9 swap-s2-c
  ∷ at 10 swap-s2-h
  ∷ at 11 swap-s2-h1
  ∷ at 12 swap-s2-c
  ∷ at 13 swap-s2-s1
  ∷ at 14 swap-s2-h
  ∷ at 15 swap-s2-s1
  ∷ at 16 swap-s2-h1
  ∷ at 17 swap-s2-s1
  ∷ at 18 swap-s2-h1
  ∷ at 19 swap-s2-s1
  ∷ at 20 swap-s2-h1
  ∷ at 21 (rev (rise C6))
  ∷ at 22 swap-s2-h1
  ∷ []) E.refl

C15-part13 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ ↑ • CZ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S • S • S • S • H • S • CZ • H • S • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S • CZ • H • H ↑ • S ≈ ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ • CZ ↑ • S ↑ • S ↑ ↑ • S ↑ • S ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S • S • S • S • H • S • CZ • H • S • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S • CZ • H • H ↑ • S
C15-part13 = prove
  (ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ ↑ • CZ ↑ • S ↑ ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S • S • S • S • H • S • CZ • H • S • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S • CZ • H • H ↑ • S)
  (ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ • CZ ↑ • S ↑ • S ↑ ↑ • S ↑ • S ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S • S • S • S • H • S • CZ • H • S • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S • CZ • H • H ↑ • S)
  ( at 23 (rev (rise C6))
  ∷ at 6 swap-s2-h
  ∷ at 7 swap-s2-h1
  ∷ at 8 swap-s2-c
  ∷ at 9 swap-s2-h
  ∷ at 10 swap-s2-h1
  ∷ at 11 swap-s2-c
  ∷ at 12 swap-s2-s1
  ∷ at 13 swap-s2-h
  ∷ at 14 swap-s2-s1
  ∷ at 15 swap-s2-h1
  ∷ at 16 swap-s2-s1
  ∷ at 17 swap-s2-h1
  ∷ at 18 swap-s2-s1
  ∷ at 19 swap-s2-h1
  ∷ at 20 (rev (rise C6))
  ∷ at 21 swap-s2-h1
  ∷ at 25 swap-s2-s1
  ∷ at 24 swap-s2-s1
  ∷ at 26 swap-s2-s1
  ∷ at 25 swap-s2-s1
  ∷ at 27 swap-s2-s1
  ∷ at 26 swap-s2-s1
  ∷ at 28 swap-s2-s1
  ∷ at 27 swap-s2-s1
  ∷ at 22 (rev (rise C6))
  ∷ at 23 swap-s2-s1
  ∷ at 24 swap-s2-s1
  ∷ at 25 swap-s2-s1
  ∷ at 26 swap-s2-s1
  ∷ at 22 (rise C7)
  ∷ at 4 (rev (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ • CZ ↑ • S ↑ • S ↑ • S ↑ • S ↑ ↑)))
  ∷ at 27 (rev (rise (rise C4)))
  ∷ at 3 (rev (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ • CZ ↑ • S ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑)))
  ∷ at 30 (rev (rise (rise V)))
  ∷ at 32 (rev (rise C6))
  ∷ at 24 swap-s1-s2
  ∷ at 23 swap-s1-s2
  ∷ []) E.refl

C15-part14 : (₃₊ n) ⊢ ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ • CZ ↑ • S ↑ • S ↑ ↑ • S ↑ • S ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S • S • S • S • H • S • CZ • H • S • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S • CZ • H • H ↑ • S ≈ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • H ↑ • S ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S • CZ • H • S • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S • CZ • H • H ↑ • S
C15-part14 = prove
  (ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ • CZ ↑ • S ↑ • S ↑ ↑ • S ↑ • S ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S • S • S • S • H • S • CZ • H • S • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S • CZ • H • H ↑ • S)
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • H ↑ • S ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S • CZ • H • S • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S • CZ • H • H ↑ • S)
  ( at 25 swap-s1-h2
  ∷ at 24 swap-s1-h2
  ∷ at 26 swap-s1-s2
  ∷ at 25 swap-s1-s2
  ∷ at 27 swap-s1-h2
  ∷ at 26 swap-s1-h2
  ∷ at 28 swap-s1-s2
  ∷ at 27 swap-s1-s2
  ∷ at 29 swap-s1-s2
  ∷ at 26 (rev (rise C8))
  ∷ at 29 (rev (rise (rise C2)))
  ∷ at 30 (rise (rise C4))
  ∷ at 3 (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ • CZ ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑))
  ∷ at 0 (rev C1)
  ∷ at 31 swap-s1-s2
  ∷ at 32 swap-s1-h2
  ∷ at 5 (rev (central 7 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ • CZ ↑)))
  ∷ at 24 (rev (rise C10))
  ∷ at 23 (rise C5)
  ∷ at 20 (rev (rise C3))
  ∷ at 15 (rise C4)
  ∷ at 5 (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S ↑ • H • S ↑))
  ∷ at 15 (rise C3)
  ∷ at 21 C3
  ∷ at 20 swap-h2-h
  ∷ at 19 swap-c1-h
  ∷ at 18 swap-h2-h
  ∷ at 17 swap-s1-h
  ∷ at 16 swap-h1-h
  ∷ at 15 swap-c1-h
  ∷ at 14 C2
  ∷ at 13 (rev (rise C2))
  ∷ at 7 (rev (rise (rise C3)))
  ∷ at 18 (rev (rise C3))
  ∷ at 21 (rise V)
  ∷ at 6 (central 1 (CZ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑))
  ∷ at 24 (rev (rise C2))
  ∷ at 10 (rev (rise (rise C2)))
  ∷ []) E.refl

C15-part15 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • H ↑ • S ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S • CZ • H • S • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S • CZ • H • H ↑ • S ≈ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ • S ↑ • H ↑ ↑ • S ↑ • CZ ↑ • H ↑ ↑ • S • CZ • H • S • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • S • H ↑ ↑ • CZ • H • H ↑ • S
C15-part15 = prove
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • H ↑ • S ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S • CZ • H • S • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S • CZ • H • H ↑ • S)
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ • S ↑ • H ↑ ↑ • S ↑ • CZ ↑ • H ↑ ↑ • S • CZ • H • S • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • S • H ↑ ↑ • CZ • H • H ↑ • S)
  ( at 13 swap-s2-h
  ∷ at 12 swap-s2-h
  ∷ at 14 swap-s2-h1
  ∷ at 13 swap-s2-h1
  ∷ at 15 swap-s2-c
  ∷ at 14 swap-s2-c
  ∷ at 16 swap-s2-h
  ∷ at 15 swap-s2-h
  ∷ at 17 swap-s2-h1
  ∷ at 16 swap-s2-h1
  ∷ at 18 swap-s2-c
  ∷ at 17 swap-s2-c
  ∷ at 19 swap-s2-h1
  ∷ at 18 swap-s2-h1
  ∷ at 20 swap-s2-s1
  ∷ at 19 swap-s2-s1
  ∷ at 21 swap-s2-s1
  ∷ at 20 swap-s2-s1
  ∷ at 22 swap-s2-s1
  ∷ at 21 swap-s2-s1
  ∷ at 23 swap-s2-h1
  ∷ at 22 swap-s2-h1
  ∷ at 24 swap-s2-s1
  ∷ at 23 swap-s2-s1
  ∷ at 25 swap-s2-h1
  ∷ at 24 swap-s2-h1
  ∷ at 26 swap-s2-h1
  ∷ at 25 swap-s2-h1
  ∷ at 27 swap-s2-s1
  ∷ at 26 swap-s2-s1
  ∷ at 28 swap-s2-s1
  ∷ at 27 swap-s2-s1
  ∷ at 33 swap-s1-h2
  ∷ at 32 swap-h1-h2
  ∷ at 25 (rev (rise C9))
  ∷ at 30 swap-h2-h1
  ∷ at 29 (rise C2)
  ∷ at 51 swap-h2-s
  ∷ []) E.refl

C15-part16 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ • S ↑ • H ↑ ↑ • S ↑ • CZ ↑ • H ↑ ↑ • S • CZ • H • S • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • S • H ↑ ↑ • CZ • H • H ↑ • S ≈ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ • H ↑ ↑ • S • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S • S ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ • H • S • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • H • H ↑ • S
C15-part16 = prove
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ • S ↑ • H ↑ ↑ • S ↑ • CZ ↑ • H ↑ ↑ • S • CZ • H • S • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • S • H ↑ ↑ • CZ • H • H ↑ • S)
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ • H ↑ ↑ • S • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S • S ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ • H • S • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • H • H ↑ • S)
  ( at 50 swap-h1-s
  ∷ at 49 swap-c1-s
  ∷ at 48 swap-h2-s
  ∷ at 47 swap-h1-s
  ∷ at 46 swap-c1-s
  ∷ at 45 swap-h1-s
  ∷ at 48 swap-h1-h2
  ∷ at 51 swap-h1-h2
  ∷ at 38 (rev (rise C3))
  ∷ at 30 (rev (rise C7))
  ∷ at 31 swap-s1-h2
  ∷ at 32 swap-s1-s
  ∷ at 36 swap-s-h1
  ∷ at 37 swap-s-s1
  ∷ at 38 swap-s-s1
  ∷ at 39 swap-s-s1
  ∷ at 40 swap-s-s1
  ∷ at 41 swap-s-c1
  ∷ at 43 swap-h2-h1
  ∷ at 42 swap-s-h1
  ∷ at 43 swap-s-h2
  ∷ at 44 swap-s-c1
  ∷ at 45 swap-s-h2
  ∷ at 33 (rev C6)
  ∷ at 28 swap-s1-h2
  ∷ at 29 (rev (rise C7))
  ∷ at 30 swap-s1-h2
  ∷ at 31 swap-s1-s
  ∷ at 34 swap-s1-h
  ∷ at 45 swap-h2-s
  ∷ at 44 swap-c1-s
  ∷ at 43 swap-h2-s
  ∷ at 42 swap-h1-s
  ∷ at 41 swap-c1-s
  ∷ at 40 swap-s1-s
  ∷ at 32 (rev C6)
  ∷ at 27 swap-s1-h2
  ∷ at 28 (rev (rise C7))
  ∷ []) E.refl

C15-part17 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ • H ↑ ↑ • S • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S • S ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ • H • S • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • H • H ↑ • S ≈ ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S • CZ • H • S • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • CZ • H ↑ ↑ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S • H ↑ • CZ • H • S • H ↑
C15-part17 = prove
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ • H ↑ ↑ • S • CZ • S ↑ • H • S ↑ • H ↑ • S ↑ • S ↑ • S ↑ • S • S ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ • H • S • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • H • H ↑ • S)
  (ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S • CZ • H • S • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • CZ • H ↑ ↑ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S • H ↑ • CZ • H • S • H ↑)
  ( at 29 swap-s1-h2
  ∷ at 30 swap-s1-s
  ∷ at 33 swap-s1-h
  ∷ at 39 swap-s1-s
  ∷ at 31 (rev C6)
  ∷ at 32 swap-s1-h
  ∷ at 38 swap-s1-s
  ∷ at 37 swap-s1-s
  ∷ at 36 swap-h1-s
  ∷ at 35 swap-s1-s
  ∷ at 34 swap-s1-s
  ∷ at 33 swap-s1-s
  ∷ at 49 swap-s-h1
  ∷ at 52 swap-h2-h1
  ∷ at 6 (rev (central 1 (CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S • CZ • H • S)))
  ∷ at 33 (rev (rise U))
  ∷ at 44 swap-h1-s
  ∷ at 39 (rev (rise C5))
  ∷ at 46 swap-s-h1
  ∷ at 47 swap-s-c1
  ∷ at 48 swap-s-h1
  ∷ at 49 swap-s-h2
  ∷ at 50 swap-s-c1
  ∷ at 51 swap-s-h2
  ∷ at 56 swap-h1-s
  ∷ at 40 (rise C10)
  ∷ at 6 (central 7 (CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S • CZ • H • S • H ↑ • S ↑ • H ↑ • S ↑ • CZ ↑ • H ↑ • CZ ↑))
  ∷ at 0 C1
  ∷ at 38 (rise C6)
  ∷ at 40 swap-h2-s1
  ∷ at 39 (rise C7)
  ∷ at 37 swap-h1-s2
  ∷ at 36 (rise C6)
  ∷ at 0 (rev C1)
  ∷ at 6 (rev (central 7 (CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S • CZ • H • S • H ↑)))
  ∷ at 34 (rev (rise C11))
  ∷ at 36 (rise C5)
  ∷ at 41 swap-h2-c
  ∷ []) E.refl

C15-part18 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S • CZ • H • S • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • CZ • H ↑ ↑ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S • H ↑ • CZ • H • S • H ↑ ≈ ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • S • H • S • S ↑ • CZ • H • S • H ↑
C15-part18 = prove
  (ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S • CZ • H • S • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • CZ • H ↑ ↑ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S • H ↑ • CZ • H • S • H ↑)
  (ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • S • H • S • S ↑ • CZ • H • S • H ↑)
  ( at 40 swap-s2-c
  ∷ at 39 swap-h2-c
  ∷ at 42 swap-h2-h
  ∷ at 41 swap-s2-h
  ∷ at 40 swap-h2-h
  ∷ at 43 swap-h2-h1
  ∷ at 42 swap-s2-h1
  ∷ at 41 swap-h2-h1
  ∷ at 50 swap-s-h1
  ∷ at 49 swap-h2-h1
  ∷ at 42 (rev (rise B1))
  ∷ at 32 swap-s-h1
  ∷ at 33 swap-s-c1
  ∷ at 34 swap-s-h1
  ∷ at 35 swap-s-h2
  ∷ at 36 swap-s-s2
  ∷ at 37 swap-s-c1
  ∷ at 47 swap-s1-h2
  ∷ at 46 swap-h1-h2
  ∷ at 48 swap-s1-s
  ∷ at 47 swap-h1-s
  ∷ at 38 (rev C7)
  ∷ at 0 (rev C1)
  ∷ at 48 swap-h-h1
  ∷ at 47 swap-s-h1
  ∷ at 49 swap-h-c1
  ∷ at 48 swap-s-c1
  ∷ at 50 swap-h-h1
  ∷ at 49 swap-s-h1
  ∷ at 51 swap-h-h2
  ∷ at 50 swap-s-h2
  ∷ at 52 swap-h-c1
  ∷ at 51 swap-s-c1
  ∷ at 53 swap-h-h2
  ∷ at 52 swap-s-h2
  ∷ at 55 swap-s-h1
  ∷ at 54 swap-h-h1
  ∷ at 53 swap-s-h1
  ∷ []) E.refl

C15-part19 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • S • H • S • S ↑ • CZ • H • S • H ↑ ≈ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S • CZ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ • H ↑ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • H • CZ • H ↑
C15-part19 = prove
  (ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • S • H • S • S ↑ • CZ • H • S • H ↑)
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S • CZ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ • H ↑ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • H • CZ • H ↑)
  ( at 7 (rev (central 7 (CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑)))
  ∷ at 47 (rev C11)
  ∷ at 29 swap-h2-s
  ∷ at 28 swap-c1-s
  ∷ at 27 swap-h2-s
  ∷ at 26 swap-h1-s
  ∷ at 25 swap-c1-s
  ∷ at 24 swap-h1-s
  ∷ at 25 (rev C5)
  ∷ at 39 (rev (rise C6))
  ∷ at 11 swap-h2-h
  ∷ at 12 swap-h2-h1
  ∷ at 13 swap-h2-c
  ∷ at 14 swap-h2-h
  ∷ at 15 swap-h2-h1
  ∷ at 16 swap-h2-c
  ∷ at 17 swap-h2-h1
  ∷ at 18 swap-h2-s1
  ∷ at 19 swap-h2-s1
  ∷ at 20 swap-h2-s1
  ∷ at 21 swap-h2-h1
  ∷ at 22 swap-h2-s1
  ∷ at 23 swap-h2-s
  ∷ at 24 swap-h2-c
  ∷ at 25 (rev (rise C5))
  ∷ at 31 swap-h1-h2
  ∷ at 26 (rev (rise (rise C2)))
  ∷ at 26 (rev (rise C2))
  ∷ at 27 swap-h1-h2
  ∷ at 28 swap-h1-h2
  ∷ at 28 (rev (rise C5))
  ∷ at 29 (rev (rise (rise C2)))
  ∷ at 29 (rev (rise C2))
  ∷ at 30 swap-h1-h2
  ∷ at 34 swap-h2-h1
  ∷ at 30 (rev C5)
  ∷ at 31 swap-c-h2
  ∷ at 39 swap-h2-c
  ∷ []) E.refl

C15-part20 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S • CZ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ • H ↑ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • H • CZ • H ↑ ≈ ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S • CZ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S • H • S • S ↑ • CZ • H • S • S ↑ ↑ • H ↑ ↑ • H ↑ • S • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • H • S • CZ • H • S • H ↑
C15-part20 = prove
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S • CZ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ • H ↑ ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • H • CZ • H ↑)
  (ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S • CZ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S • H • S • S ↑ • CZ • H • S • S ↑ ↑ • H ↑ ↑ • H ↑ • S • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • H • S • CZ • H • S • H ↑)
  ( at 40 swap-h2-h1
  ∷ at 43 swap-h2-h1
  ∷ at 46 swap-h2-c
  ∷ at 48 swap-h-h1
  ∷ at 47 swap-h2-h1
  ∷ at 49 swap-h-c1
  ∷ at 50 swap-h-h1
  ∷ at 51 swap-h-h2
  ∷ at 52 swap-h-c1
  ∷ at 53 swap-h-s2
  ∷ at 61 swap-h2-h1
  ∷ at 62 swap-h2-c
  ∷ at 32 C14
  ∷ at 41 swap-c-h2
  ∷ at 42 C11
  ∷ at 7 (central 7 (CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S • CZ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ • H ↑ ↑ • S ↑ ↑ • H • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑))
  ∷ at 0 C1
  ∷ at 43 swap-s-s1
  ∷ at 42 swap-h-s1
  ∷ at 41 swap-s-s1
  ∷ at 40 swap-h2-s1
  ∷ at 35 (rise B1)
  ∷ at 29 swap-c-h2
  ∷ at 30 swap-c-s2
  ∷ at 34 swap-h1-h2
  ∷ at 33 swap-c-h2
  ∷ at 32 swap-h-h2
  ∷ at 31 swap-c-h2
  ∷ at 35 swap-h1-s2
  ∷ at 36 swap-h1-h2
  ∷ at 43 swap-h2-s
  ∷ at 42 swap-h1-s
  ∷ at 41 swap-c1-s
  ∷ at 40 swap-h2-s
  ∷ at 39 swap-h1-s
  ∷ at 38 swap-c1-s
  ∷ at 32 C11
  ∷ at 6 (central 7 (CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S • CZ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑))
  ∷ []) E.refl

C15-part21 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S • CZ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S • H • S • S ↑ • CZ • H • S • S ↑ ↑ • H ↑ ↑ • H ↑ • S • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • H • S • CZ • H • S • H ↑ ≈ ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S • CZ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S • S ↑ • H • S • H • S • H • S • S ↑ • S ↑ • S • S • H • S ↑ ↑ • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ • H ↑ • H • S
C15-part21 = prove
  (ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S • CZ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S • H • S • S ↑ • CZ • H • S • S ↑ ↑ • H ↑ ↑ • H ↑ • S • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • H • S • CZ • H • S • H ↑)
  (ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S • CZ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S • S ↑ • H • S • H • S • H • S • S ↑ • S ↑ • S • S • H • S ↑ ↑ • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ • H ↑ • H • S)
  ( at 0 C1
  ∷ at 40 swap-h1-s
  ∷ at 39 swap-h2-s
  ∷ at 38 swap-s2-s
  ∷ at 47 swap-h2-h
  ∷ at 46 swap-h1-h
  ∷ at 45 swap-c1-h
  ∷ at 44 swap-h2-h
  ∷ at 43 swap-h1-h
  ∷ at 42 swap-c1-h
  ∷ at 41 swap-h1-h
  ∷ at 40 swap-h2-h
  ∷ at 39 swap-s2-h
  ∷ at 48 swap-h2-s
  ∷ at 47 swap-h1-s
  ∷ at 46 swap-c1-s
  ∷ at 45 swap-h2-s
  ∷ at 44 swap-h1-s
  ∷ at 43 swap-c1-s
  ∷ at 35 C9
  ∷ at 44 swap-h1-s
  ∷ at 43 swap-h2-s
  ∷ at 42 swap-s2-s
  ∷ at 54 swap-s-h1
  ∷ at 53 swap-h-h1
  ∷ at 41 C7
  ∷ at 37 swap-s-s1
  ∷ at 38 swap-s-s1
  ∷ at 42 swap-c-s2
  ∷ at 43 swap-c-h2
  ∷ at 39 V
  ∷ at 5 (central 1 (CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S • CZ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S • H • S • S ↑ • H • S • S ↑ • S ↑))
  ∷ at 34 swap-s-s1
  ∷ at 33 swap-h-s1
  ∷ at 39 swap-s1-h
  ∷ at 38 swap-s1-h
  ∷ at 40 swap-s1-s
  ∷ at 39 swap-s1-s
  ∷ []) E.refl

C15-part22 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S • CZ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S • S ↑ • H • S • H • S • H • S • S ↑ • S ↑ • S • S • H • S ↑ ↑ • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ • H ↑ • H • S ≈ ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S • CZ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S • S ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ • S ↑ • S ↑ ↑ • H ↑ • S • S • H • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ • H ↑ • H • S
C15-part22 = prove
  (ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S • CZ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S • S ↑ • H • S • H • S • H • S • S ↑ • S ↑ • S • S • H • S ↑ ↑ • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ • H ↑ • H • S)
  (ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S • CZ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S • S ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ • S ↑ • S ↑ ↑ • H ↑ • S • S • H • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ • H ↑ • H • S)
  ( at 44 swap-h-s2
  ∷ at 43 swap-s-s2
  ∷ at 42 swap-s-s2
  ∷ at 41 swap-s1-s2
  ∷ at 40 swap-s1-s2
  ∷ at 45 swap-h-h2
  ∷ at 44 swap-s-h2
  ∷ at 43 swap-s-h2
  ∷ at 42 swap-s1-h2
  ∷ at 41 swap-s1-h2
  ∷ at 34 C4
  ∷ at 6 (central 1 (CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S • CZ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S • S ↑))
  ∷ at 29 swap-h1-h2
  ∷ at 30 swap-h1-s2
  ∷ at 31 swap-h1-h2
  ∷ at 32 swap-h1-s
  ∷ at 34 swap-s1-s2
  ∷ at 33 swap-h1-s2
  ∷ at 35 swap-s1-h2
  ∷ at 34 swap-h1-h2
  ∷ at 33 (rev (rise C3))
  ∷ at 36 swap-s1-s2
  ∷ at 35 swap-s1-s2
  ∷ at 34 swap-s1-s2
  ∷ at 37 swap-s1-h2
  ∷ at 36 swap-s1-h2
  ∷ at 35 swap-s1-h2
  ∷ at 6 (rev (central 1 (CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S • CZ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S • S ↑ • S ↑ ↑ • H ↑ ↑)))
  ∷ at 35 (rev (rise U))
  ∷ at 35 (rev (rise (rise C3)))
  ∷ at 30 swap-h2-s
  ∷ at 29 swap-s2-s
  ∷ at 28 swap-h2-s
  ∷ at 31 swap-h2-s1
  ∷ at 30 swap-s2-s1
  ∷ at 29 swap-h2-s1
  ∷ at 38 swap-s2-h1
  ∷ at 39 swap-s2-s1
  ∷ []) E.refl

C15-part23 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S • CZ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S • S ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ • S ↑ • S ↑ ↑ • H ↑ • S • S • H • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ • H ↑ • H • S ≈ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ • H ↑ • H • S
C15-part23 = prove
  (ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S • CZ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S • S ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ • S ↑ • S ↑ ↑ • H ↑ • S • S • H • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ • H ↑ • H • S)
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ • H ↑ • H • S)
  ( at 40 swap-s2-h1
  ∷ at 41 swap-s2-s
  ∷ at 30 (rise (rise C4))
  ∷ at 6 (central 1 (CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S • CZ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S • S ↑))
  ∷ at 26 swap-h1-h2
  ∷ at 28 swap-c1-s
  ∷ at 35 swap-h1-s
  ∷ at 34 swap-s1-s
  ∷ at 33 swap-h1-s
  ∷ at 32 swap-s2-s
  ∷ at 31 swap-s2-s
  ∷ at 30 swap-s1-s
  ∷ at 37 swap-s2-s
  ∷ at 23 (rev C7)
  ∷ at 24 swap-s-c1
  ∷ at 25 swap-s-h2
  ∷ at 26 swap-s-h1
  ∷ at 29 swap-c1-s
  ∷ at 36 swap-h1-s
  ∷ at 35 swap-s1-s
  ∷ at 34 swap-h1-s
  ∷ at 33 swap-s2-s
  ∷ at 32 swap-s2-s
  ∷ at 31 swap-s1-s
  ∷ at 30 swap-c1-s
  ∷ at 32 swap-s1-s2
  ∷ at 33 swap-s1-s2
  ∷ at 38 swap-s2-h
  ∷ at 37 swap-h1-h
  ∷ at 36 swap-s1-h
  ∷ at 35 swap-h1-h
  ∷ at 34 swap-s1-h
  ∷ at 27 C3
  ∷ at 30 swap-h-s1
  ∷ at 29 swap-s2-s1
  ∷ at 28 swap-s2-s1
  ∷ at 35 swap-s2-c
  ∷ at 36 swap-s2-h1
  ∷ []) E.refl

C15-part24 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ • H ↑ • H • S ≈ CZ ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ ↑ • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • H • H ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • H • S
C15-part24 = prove
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ • H ↑ • H • S)
  (CZ ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ ↑ • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • H • H ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • H • S)
  ( at 27 (rise C7)
  ∷ at 36 swap-h1-s2
  ∷ at 35 swap-c-s2
  ∷ at 34 swap-h1-s2
  ∷ at 33 swap-s1-s2
  ∷ at 32 swap-h1-s2
  ∷ at 31 swap-h-s2
  ∷ at 28 (rise C6)
  ∷ at 31 swap-s2-h
  ∷ at 30 swap-s2-h
  ∷ at 29 swap-c1-h
  ∷ at 28 swap-s2-h
  ∷ at 27 swap-s1-h
  ∷ at 26 swap-h1-h
  ∷ at 22 (rev C6)
  ∷ at 23 (rev (rise C7))
  ∷ at 24 swap-s1-h2
  ∷ at 25 swap-s1-h
  ∷ at 32 swap-s2-h1
  ∷ at 31 swap-s2-h1
  ∷ at 33 swap-s2-s1
  ∷ at 32 swap-s2-s1
  ∷ at 39 swap-h1-h2
  ∷ at 43 swap-h2-c
  ∷ at 44 swap-h2-h1
  ∷ at 0 (rev (central 7 (CZ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H)))
  ∷ at 19 (rev (rise C11))
  ∷ at 21 (rise C6)
  ∷ at 22 (rise C6)
  ∷ at 20 swap-h1-s2
  ∷ at 21 swap-h1-s2
  ∷ at 19 (rise C6)
  ∷ at 20 (rise C6)
  ∷ at 21 (rev (rise (rise C2)))
  ∷ at 17 swap-h2-h
  ∷ at 16 swap-c1-h
  ∷ at 17 (rise C8)
  ∷ at 3 swap-h2-h
  ∷ []) E.refl

C15-part25 : (₃₊ n) ⊢ CZ ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ ↑ • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • H • H ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • H • S ≈ CZ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ • CZ • H • S ↑ ↑ • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • H • H ↑ ↑ • S ↑ • S ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • H • S
C15-part25 = prove
  (CZ ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ ↑ • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • H • H ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • H • S)
  (CZ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ • CZ • H • S ↑ ↑ • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • H • H ↑ ↑ • S ↑ • S ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • H • S)
  ( at 4 swap-h2-h1
  ∷ at 5 swap-h2-c
  ∷ at 6 swap-h2-h
  ∷ at 7 swap-h2-h1
  ∷ at 8 swap-h2-c
  ∷ at 9 swap-h2-h1
  ∷ at 10 swap-h2-s1
  ∷ at 11 swap-h2-s1
  ∷ at 12 swap-h2-s1
  ∷ at 13 swap-h2-h1
  ∷ at 14 swap-h2-c
  ∷ at 15 swap-h2-h
  ∷ at 19 swap-s1-s2
  ∷ at 21 swap-s1-h2
  ∷ at 20 swap-s1-h2
  ∷ at 16 (rise (rise C2))
  ∷ at 15 swap-h-s2
  ∷ at 14 swap-c-s2
  ∷ at 13 swap-h1-s2
  ∷ at 12 swap-s1-s2
  ∷ at 11 swap-s1-s2
  ∷ at 10 swap-s1-s2
  ∷ at 9 swap-h1-s2
  ∷ at 8 swap-c-s2
  ∷ at 7 swap-h1-s2
  ∷ at 6 swap-h-s2
  ∷ at 5 swap-c-s2
  ∷ at 4 swap-h1-s2
  ∷ at 3 swap-h-s2
  ∷ at 16 swap-h-s2
  ∷ at 15 swap-c-s2
  ∷ at 14 swap-h1-s2
  ∷ at 13 swap-s1-s2
  ∷ at 12 swap-s1-s2
  ∷ at 11 swap-s1-s2
  ∷ at 10 swap-h1-s2
  ∷ at 9 swap-c-s2
  ∷ at 8 swap-h1-s2
  ∷ []) E.refl

C15-part26 : (₃₊ n) ⊢ CZ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ • CZ • H • S ↑ ↑ • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • H • H ↑ ↑ • S ↑ • S ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • H • S ≈ CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • S • H ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ • S ↑ • H ↑ • H • S ↑ • S ↑ • H ↑ ↑ • CZ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • H • S
C15-part26 = prove
  (CZ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H • H ↑ • CZ • H • S ↑ ↑ • H ↑ • CZ • H ↑ • S ↑ • S ↑ • S ↑ • H ↑ • CZ • H • H ↑ ↑ • S ↑ • S ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • H • S)
  (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • S • H ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ • S ↑ • H ↑ • H • S ↑ • S ↑ • H ↑ ↑ • CZ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • H • S)
  ( at 7 swap-h-s2
  ∷ at 6 swap-c-s2
  ∷ at 5 swap-h1-s2
  ∷ at 4 swap-h-s2
  ∷ at 1 (rise (rise C3))
  ∷ at 9 (rev (rise C2))
  ∷ at 20 (rev (rise (rise C3)))
  ∷ at 7 (rev C3)
  ∷ at 36 swap-h2-h1
  ∷ at 41 swap-h1-h2
  ∷ at 40 swap-c-h2
  ∷ at 39 swap-h1-h2
  ∷ at 36 (rev (rise (rise C3)))
  ∷ at 10 swap-s-h1
  ∷ at 9 swap-s-h1
  ∷ at 11 swap-s-s1
  ∷ at 10 swap-s-s1
  ∷ at 12 swap-s-h1
  ∷ at 11 swap-s-h1
  ∷ at 13 swap-s-h1
  ∷ at 12 swap-s-h1
  ∷ at 14 swap-s-s1
  ∷ at 13 swap-s-s1
  ∷ at 15 swap-s-s1
  ∷ at 20 swap-h2-s1
  ∷ at 21 swap-h2-s1
  ∷ at 12 (rev C8)
  ∷ at 37 swap-s2-h1
  ∷ at 36 swap-s2-h1
  ∷ at 35 swap-s2-h1
  ∷ at 41 swap-h2-h1
  ∷ at 42 swap-h2-c
  ∷ at 43 swap-h2-h1
  ∷ at 33 (rise C6)
  ∷ at 35 swap-h1-s2
  ∷ at 34 (rise C6)
  ∷ at 36 swap-h1-s2
  ∷ at 35 (rise C6)
  ∷ []) E.refl

C15-part27 : (₃₊ n) ⊢ CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • S • H ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ • S ↑ • H ↑ • H • S ↑ • S ↑ • H ↑ ↑ • CZ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • H • S ≈ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • S • H ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ • S ↑ • H ↑ • H • S ↑ • H ↑ ↑ • CZ ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • S ↑ ↑ • CZ ↑ • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • H • S
C15-part27 = prove
  (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • S • H ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ • S ↑ • H ↑ • H • S ↑ • S ↑ • H ↑ ↑ • CZ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • H • S)
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • S • H ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ • S ↑ • H ↑ • H • S ↑ • H ↑ ↑ • CZ ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • S ↑ ↑ • CZ ↑ • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • H • S)
  ( at 32 swap-h1-s2
  ∷ at 31 swap-c-s2
  ∷ at 30 swap-h1-s2
  ∷ at 29 (rise C6)
  ∷ at 33 swap-h1-s2
  ∷ at 32 swap-c-s2
  ∷ at 31 swap-h1-s2
  ∷ at 30 (rise C6)
  ∷ at 34 swap-h1-s2
  ∷ at 33 swap-c-s2
  ∷ at 32 swap-h1-s2
  ∷ at 37 swap-h1-s2
  ∷ at 38 swap-h1-h2
  ∷ at 31 (rise C6)
  ∷ at 28 swap-h1-s2
  ∷ at 27 (rise C6)
  ∷ at 29 swap-h1-s2
  ∷ at 28 (rise C6)
  ∷ at 30 swap-h1-s2
  ∷ at 29 (rise C6)
  ∷ at 0 (rev C1)
  ∷ at 7 (rev (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • S • H ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ • S ↑ • H ↑ • H • S ↑ • S ↑ • H ↑ ↑ • CZ ↑ • S ↑ ↑)))
  ∷ at 30 (rev (rise (rise U)))
  ∷ at 41 swap-h2-h1
  ∷ at 46 swap-h1-h2
  ∷ at 45 swap-c-h2
  ∷ at 44 swap-h1-h2
  ∷ at 39 (rise C6)
  ∷ at 38 swap-h1-s2
  ∷ at 37 swap-c-s2
  ∷ at 36 swap-h1-s2
  ∷ at 41 swap-h1-h2
  ∷ at 44 swap-h2-h1
  ∷ at 45 swap-h2-c
  ∷ at 46 swap-h2-h1
  ∷ at 35 (rise C6)
  ∷ at 26 swap-s1-h2
  ∷ at 27 (rev (rise C7))
  ∷ []) E.refl

C15-part28 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • S • H ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ • S ↑ • H ↑ • H • S ↑ • H ↑ ↑ • CZ ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • S ↑ ↑ • CZ ↑ • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • H • S ≈ CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • S • H ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ • H • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • S ↑ • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • H • S
C15-part28 = prove
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • S • H ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ • S ↑ • H ↑ • H • S ↑ • H ↑ ↑ • CZ ↑ • S ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • S ↑ ↑ • CZ ↑ • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • H • S)
  (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • S • H ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ • H • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • S ↑ • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • H • S)
  ( at 28 swap-s1-s2
  ∷ at 29 swap-s1-h2
  ∷ at 30 swap-s1-s2
  ∷ at 31 swap-s1-h2
  ∷ at 32 (rev (rise C7))
  ∷ at 34 swap-h1-s2
  ∷ at 32 (rev (rise K1))
  ∷ at 38 (rise C2)
  ∷ at 37 (rise C5)
  ∷ at 36 (rise C2)
  ∷ at 33 (rev (rise C3))
  ∷ at 31 swap-h2-h1
  ∷ at 30 swap-s2-h1
  ∷ at 29 swap-h2-h1
  ∷ at 28 swap-s2-h1
  ∷ at 32 swap-h2-s1
  ∷ at 31 swap-s2-s1
  ∷ at 30 swap-h2-s1
  ∷ at 29 swap-s2-s1
  ∷ at 33 swap-h2-s1
  ∷ at 32 swap-s2-s1
  ∷ at 31 swap-h2-s1
  ∷ at 34 swap-h2-s1
  ∷ at 33 swap-s2-s1
  ∷ at 35 swap-h2-s1
  ∷ at 30 (rev (rise B2))
  ∷ at 30 (rise C6)
  ∷ at 29 swap-s1-s2
  ∷ at 28 swap-h1-s2
  ∷ at 27 (rise C6)
  ∷ at 23 swap-h1-h
  ∷ at 22 swap-s1-h
  ∷ at 25 swap-s1-h2
  ∷ at 24 swap-h1-h2
  ∷ at 23 swap-s1-h2
  ∷ at 36 swap-h2-s1
  ∷ at 0 (rev (central 7 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • S • H ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ • H • H ↑ ↑)))
  ∷ at 17 (rev (rise C11))
  ∷ []) E.refl

C15-part29 : (₃₊ n) ⊢ CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • S • H ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ • H • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • S ↑ • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • H • S ≈ CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • H ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • CZ • H • CZ • H • S • H • CZ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ • H • S • H ↑ • H ↑ ↑
C15-part29 = prove
  (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • S • H ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ • H • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • S ↑ • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • H • S)
  (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • H ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • CZ • H • CZ • H • S • H • CZ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ • H • S • H ↑ • H ↑ ↑)
  ( at 19 (rise C5)
  ∷ at 15 swap-h-h2
  ∷ at 16 swap-h-c1
  ∷ at 17 swap-h-h1
  ∷ at 18 swap-h-h2
  ∷ at 19 swap-h-s2
  ∷ at 20 swap-h-c1
  ∷ at 21 swap-h-h1
  ∷ at 24 swap-h2-c
  ∷ at 25 swap-h2-h1
  ∷ at 28 swap-h2-h1
  ∷ at 33 swap-h1-h2
  ∷ at 32 swap-c-h2
  ∷ at 22 (rev C5)
  ∷ at 8 swap-s-h1
  ∷ at 9 swap-s-s1
  ∷ at 10 swap-s-h1
  ∷ at 11 (rev C7)
  ∷ at 12 swap-s-h1
  ∷ at 13 swap-s-s1
  ∷ at 14 swap-s-h2
  ∷ at 15 swap-s-c1
  ∷ at 16 swap-s-h1
  ∷ at 17 swap-s-h2
  ∷ at 18 swap-s-s2
  ∷ at 19 swap-s-c1
  ∷ at 20 swap-s-h1
  ∷ at 34 swap-h2-c
  ∷ at 36 swap-h1-h
  ∷ at 35 swap-h2-h
  ∷ at 36 swap-h2-h1
  ∷ at 21 (rev C7)
  ∷ at 22 (rev C7)
  ∷ at 24 swap-h-s1
  ∷ at 22 (rev K1)
  ∷ at 41 swap-h2-s
  ∷ at 40 swap-h1-s
  ∷ at 28 C2
  ∷ []) E.refl

C15-part30 : (₃₊ n) ⊢ CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • H ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • CZ • H • CZ • H • S • H • CZ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ • H • S • H ↑ • H ↑ ↑ ≈ CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S • S ↑ ↑ • H ↑ • CZ • H • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H • S • H • H ↑ ↑ • CZ • H • S • H ↑
C15-part30 = prove
  (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • H ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • CZ • H • CZ • H • S • H • CZ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ • H • S • H ↑ • H ↑ ↑)
  (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S • S ↑ ↑ • H ↑ • CZ • H • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H • S • H • H ↑ ↑ • CZ • H • S • H ↑)
  ( at 27 C5
  ∷ at 26 swap-h-h1
  ∷ at 25 swap-s-h1
  ∷ at 24 swap-h-h1
  ∷ at 27 swap-h-h2
  ∷ at 26 swap-s-h2
  ∷ at 25 swap-h-h2
  ∷ at 28 swap-h-c1
  ∷ at 27 swap-s-c1
  ∷ at 26 swap-h-c1
  ∷ at 29 swap-h-h1
  ∷ at 28 swap-s-h1
  ∷ at 27 swap-h-h1
  ∷ at 30 swap-h-h2
  ∷ at 29 swap-s-h2
  ∷ at 28 swap-h-h2
  ∷ at 31 swap-h-c1
  ∷ at 30 swap-s-c1
  ∷ at 29 swap-h-c1
  ∷ at 32 swap-h-h1
  ∷ at 31 swap-s-h1
  ∷ at 30 swap-h-h1
  ∷ at 37 swap-h1-h2
  ∷ at 36 swap-s-h2
  ∷ at 35 swap-h-h2
  ∷ at 34 swap-c-h2
  ∷ at 18 (rev (rise C6))
  ∷ at 7 swap-s-h1
  ∷ at 8 swap-s-s1
  ∷ at 9 swap-s-h1
  ∷ at 10 (rev C7)
  ∷ at 11 swap-s-h1
  ∷ at 12 swap-s-s1
  ∷ at 13 swap-s-h2
  ∷ at 14 swap-s-c1
  ∷ at 15 swap-s-h1
  ∷ at 16 swap-s-h2
  ∷ at 17 swap-s-c1
  ∷ []) E.refl

C15-part31 : (₃₊ n) ⊢ CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S • S ↑ ↑ • H ↑ • CZ • H • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H • S • H • H ↑ ↑ • CZ • H • S • H ↑ ≈ CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • S • H • CZ • H • H ↑ • H ↑ ↑ • S • S ↑ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H • CZ • H ↑ • H ↑ ↑ • H • S
C15-part31 = prove
  (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S • S ↑ ↑ • H ↑ • CZ • H • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H • S • H • H ↑ ↑ • CZ • H • S • H ↑)
  (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • S • H • CZ • H • H ↑ • H ↑ ↑ • S • S ↑ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H • CZ • H ↑ • H ↑ ↑ • H • S)
  ( at 18 swap-s-s2
  ∷ at 19 swap-s-h1
  ∷ at 30 swap-h1-h
  ∷ at 29 swap-c1-h
  ∷ at 28 swap-h2-h
  ∷ at 27 swap-h1-h
  ∷ at 26 swap-c1-h
  ∷ at 25 swap-h2-h
  ∷ at 24 swap-h1-h
  ∷ at 31 swap-h1-s
  ∷ at 30 swap-c1-s
  ∷ at 29 swap-h2-s
  ∷ at 28 swap-h1-s
  ∷ at 27 swap-c1-s
  ∷ at 26 swap-h2-s
  ∷ at 34 swap-h2-c
  ∷ at 37 swap-s-h1
  ∷ at 36 swap-h-h1
  ∷ at 35 swap-h2-h1
  ∷ at 20 (rev C7)
  ∷ at 12 swap-s1-h2
  ∷ at 18 swap-s2-h1
  ∷ at 13 (rev (rise C7))
  ∷ at 19 swap-s2-c
  ∷ at 18 (rev (rise (rise C2)))
  ∷ at 19 swap-h2-h1
  ∷ at 20 swap-h2-c
  ∷ at 22 swap-s2-s
  ∷ at 21 swap-h2-s
  ∷ at 23 swap-s2-h
  ∷ at 22 swap-h2-h
  ∷ at 24 swap-s2-c
  ∷ at 23 swap-h2-c
  ∷ at 25 swap-s2-h
  ∷ at 24 swap-h2-h
  ∷ at 26 swap-s2-h1
  ∷ at 25 swap-h2-h1
  ∷ at 27 swap-s2-s
  ∷ []) E.refl

C15-part32 : (₃₊ n) ⊢ CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • S • H • CZ • H • H ↑ • H ↑ ↑ • S • S ↑ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H • CZ • H ↑ • H ↑ ↑ • H • S ≈ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • S • H • CZ • H • H ↑ • S • CZ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • H • S ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H • CZ ↑ • H ↑ • H ↑ ↑ • S
C15-part32 = prove
  (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • S • H • CZ • H • H ↑ • H ↑ ↑ • S • S ↑ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H • CZ • H ↑ • H ↑ ↑ • H • S)
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • S • H • CZ • H • H ↑ • S • CZ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • H • S ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H • CZ ↑ • H ↑ • H ↑ ↑ • S)
  ( at 26 swap-h2-s
  ∷ at 37 swap-h1-h2
  ∷ at 36 swap-c-h2
  ∷ at 35 swap-h-h2
  ∷ at 38 swap-h1-h
  ∷ at 27 (rev (rise B1))
  ∷ at 33 swap-h2-h
  ∷ at 34 swap-h2-c
  ∷ at 35 swap-h2-h
  ∷ at 36 swap-h2-h1
  ∷ at 33 (rev (rise C5))
  ∷ at 34 swap-c1-h
  ∷ at 35 C12
  ∷ at 36 swap-c1-h
  ∷ at 32 (rev (rise C7))
  ∷ at 33 swap-s1-h
  ∷ at 36 swap-h-c1
  ∷ at 37 swap-h-h1
  ∷ at 38 swap-h-h2
  ∷ at 30 (rise C11)
  ∷ at 0 (central 7 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • S • H • CZ • H • H ↑ • S • CZ ↑ • H ↑ • H ↑ ↑))
  ∷ at 49 swap-h2-h
  ∷ at 48 swap-h1-h
  ∷ at 47 swap-c1-h
  ∷ at 46 (rev (rise C2))
  ∷ at 44 swap-h-s1
  ∷ at 45 swap-h-h1
  ∷ at 41 (rise C9)
  ∷ at 35 swap-h1-h2
  ∷ at 39 swap-s1-s2
  ∷ at 38 swap-h1-s2
  ∷ at 37 swap-s1-s2
  ∷ at 36 swap-h1-s2
  ∷ at 47 swap-c1-h
  ∷ at 46 swap-h1-h
  ∷ at 45 swap-s2-h
  ∷ at 44 swap-s2-h
  ∷ at 43 swap-s1-h
  ∷ []) E.refl

C15-part33 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • S • H • CZ • H • H ↑ • S • CZ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • H • S ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H • CZ ↑ • H ↑ • H ↑ ↑ • S ≈ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • S • CZ • S ↑ • S • H • CZ • H ↑ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • S ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H • S • CZ ↑ • H ↑ ↑ • H ↑
C15-part33 = prove
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • S • H • CZ • H • H ↑ • S • CZ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • H • S ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H • CZ ↑ • H ↑ • H ↑ ↑ • S)
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • S • CZ • S ↑ • S • H • CZ • H ↑ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • S ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H • S • CZ ↑ • H ↑ ↑ • H ↑)
  ( at 46 swap-s2-h1
  ∷ at 45 swap-s2-h1
  ∷ at 37 (rise C4)
  ∷ at 7 (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • S • H • CZ • H • H ↑ • S • CZ ↑ • H ↑ ↑ • S ↑ ↑))
  ∷ at 0 C1
  ∷ at 29 swap-s2-h
  ∷ at 30 swap-s2-s1
  ∷ at 31 swap-s2-h1
  ∷ at 29 (rev (rise C5))
  ∷ at 27 (rise C10)
  ∷ at 0 (central 7 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • S • H • CZ • H • H ↑ • S))
  ∷ at 40 (rev (rise C6))
  ∷ at 41 swap-s2-h
  ∷ at 42 swap-s2-s1
  ∷ at 43 swap-s2-h1
  ∷ at 44 (rise (rise C3))
  ∷ at 36 swap-s1-s2
  ∷ at 40 swap-c1-h
  ∷ at 39 swap-h2-h
  ∷ at 50 swap-h2-s
  ∷ at 49 swap-h1-s
  ∷ at 48 swap-c1-s
  ∷ at 50 swap-h1-h2
  ∷ at 37 (rev (rise C7))
  ∷ at 38 swap-s1-h
  ∷ at 39 swap-s1-h2
  ∷ at 40 (rev (rise C7))
  ∷ at 36 (rev (rise C6))
  ∷ at 32 swap-h1-s
  ∷ at 37 swap-s2-h
  ∷ at 36 swap-c1-h
  ∷ at 35 swap-h2-h
  ∷ at 34 swap-s2-h
  ∷ at 33 swap-h1-h
  ∷ at 34 (rev C5)
  ∷ at 35 (rev C2)
  ∷ at 29 K1
  ∷ at 30 swap-s-s1
  ∷ []) E.refl

C15-part34 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • S • CZ • S ↑ • S • H • CZ • H ↑ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • S ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H • S • CZ ↑ • H ↑ ↑ • H ↑ ≈ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • S • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • S • H ↑ ↑ • S ↑ • H • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ • S ↑ • S • S ↑ • S • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S
C15-part34 = prove
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • S ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • S • CZ • S ↑ • S • H • CZ • H ↑ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • S ↑ ↑ • H ↑ ↑ • CZ ↑ • S ↑ • S ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H • S • CZ ↑ • H ↑ ↑ • H ↑)
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • S • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • S • H ↑ ↑ • S ↑ • H • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ • S ↑ • S • S ↑ • S • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S)
  ( at 27 C7
  ∷ at 28 C5
  ∷ at 46 swap-s-c1
  ∷ at 45 swap-h-c1
  ∷ at 47 swap-s-h2
  ∷ at 46 swap-h-h2
  ∷ at 48 swap-s-h1
  ∷ at 47 swap-h-h1
  ∷ at 38 (rise C7)
  ∷ at 39 (rise C7)
  ∷ at 37 swap-h2-s1
  ∷ at 35 (rise C6)
  ∷ at 38 swap-h2-s1
  ∷ at 36 (rise C7)
  ∷ at 37 (rise C7)
  ∷ at 25 swap-h2-h1
  ∷ at 20 (rise C7)
  ∷ at 26 swap-h2-s
  ∷ at 25 swap-h1-s
  ∷ at 24 swap-c1-s
  ∷ at 23 swap-h2-s
  ∷ at 22 swap-h1-s
  ∷ at 21 swap-c1-s
  ∷ at 20 swap-s1-s
  ∷ at 19 swap-h2-s
  ∷ at 18 swap-h1-s
  ∷ at 20 swap-h2-s1
  ∷ at 28 swap-s1-s
  ∷ at 17 C7
  ∷ at 38 (rev (rise C2))
  ∷ at 32 swap-h1-s2
  ∷ at 31 swap-c-s2
  ∷ at 33 swap-h1-h2
  ∷ at 32 swap-c-h2
  ∷ at 34 swap-h1-s2
  ∷ at 33 swap-c-s2
  ∷ at 34 C8
  ∷ at 27 swap-h2-s
  ∷ []) E.refl

C15-part35 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • S • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • S • H ↑ ↑ • S ↑ • H • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ • S ↑ • S • S ↑ • S • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S ≈ ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • S • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S • H • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ • S ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S • S ↑ • S • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S
C15-part35 = prove
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • S • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • S • H ↑ ↑ • S ↑ • H • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ • S ↑ • S • S ↑ • S • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S)
  (ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • S • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S • H • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ • S ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S • S ↑ • S • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S)
  ( at 28 swap-h2-s1
  ∷ at 29 swap-h2-h
  ∷ at 33 swap-s2-h1
  ∷ at 34 swap-s2-s1
  ∷ at 35 swap-s2-s
  ∷ at 36 swap-s2-s1
  ∷ at 38 swap-s-h1
  ∷ at 37 swap-s2-h1
  ∷ at 38 swap-s2-s
  ∷ at 30 (rise (rise U))
  ∷ at 7 (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • S • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • S • S ↑ • H))
  ∷ at 0 C1
  ∷ at 35 swap-s-s2
  ∷ at 34 swap-h1-s2
  ∷ at 33 swap-s1-s2
  ∷ at 32 swap-s-s2
  ∷ at 31 swap-s1-s2
  ∷ at 30 swap-h1-s2
  ∷ at 27 (rise (rise C3))
  ∷ at 19 swap-h1-s
  ∷ at 21 swap-s1-h
  ∷ at 20 swap-h1-h
  ∷ at 22 swap-s1-s2
  ∷ at 21 swap-h1-s2
  ∷ at 23 swap-s1-s2
  ∷ at 22 swap-h1-s2
  ∷ at 24 swap-s1-s2
  ∷ at 23 swap-h1-s2
  ∷ at 25 swap-s1-h2
  ∷ at 24 swap-h1-h2
  ∷ at 25 (rise U)
  ∷ at 0 (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • S • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S • H • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑))
  ∷ at 34 swap-s-s1
  ∷ at 35 swap-s-h1
  ∷ at 30 (rise C3)
  ∷ at 29 (rise U)
  ∷ at 1 (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • S • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S • H • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ • S ↑ • S ↑))
  ∷ at 36 swap-s1-s
  ∷ []) E.refl

C15-part36 : (₃₊ n) ⊢ ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • S • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S • H • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ • S ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S • S ↑ • S • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S ≈ ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • S • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S • H • CZ ↑ • S ↑ • S ↑ ↑ • H ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ • S ↑ • S • S ↑ • H ↑ ↑ • S ↑ • H ↑ • S ↑ • S • S ↑ • H ↑ • S ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S
C15-part36 = prove
  (ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • S • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S • H • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ • S ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • S ↑ • S • S ↑ • S • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S)
  (ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • S • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S • H • CZ ↑ • S ↑ • S ↑ ↑ • H ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ • S ↑ • S • S ↑ • H ↑ ↑ • S ↑ • H ↑ • S ↑ • S • S ↑ • H ↑ • S ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S)
  ( at 35 swap-s1-s
  ∷ at 37 swap-s1-s
  ∷ at 29 (rise C3)
  ∷ at 31 swap-s-s1
  ∷ at 33 swap-s-s1
  ∷ at 28 (rise V)
  ∷ at 2 (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • S • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S • H • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑))
  ∷ at 35 swap-s-s1
  ∷ at 32 (rise V)
  ∷ at 3 (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • S • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S • H • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ • H ↑ • S ↑ • S ↑))
  ∷ at 38 swap-s1-s
  ∷ at 37 swap-h1-s
  ∷ at 36 swap-s1-s
  ∷ at 39 swap-s1-s
  ∷ at 32 (rise V)
  ∷ at 4 (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • S • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • S • H • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ • H ↑ • S ↑))
  ∷ at 23 swap-c1-s
  ∷ at 24 swap-c1-h
  ∷ at 29 swap-h2-s1
  ∷ at 28 swap-s2-s1
  ∷ at 27 swap-s2-s1
  ∷ at 26 swap-s2-s1
  ∷ at 30 swap-h2-h1
  ∷ at 29 swap-s2-h1
  ∷ at 28 swap-s2-h1
  ∷ at 31 swap-h2-s1
  ∷ at 30 swap-s2-s1
  ∷ at 29 swap-s2-s1
  ∷ at 32 swap-h2-h1
  ∷ at 33 swap-h2-s1
  ∷ at 38 swap-s1-s
  ∷ at 37 swap-h1-s
  ∷ at 36 swap-s1-s
  ∷ at 35 swap-s1-s
  ∷ at 34 swap-h2-s
  ∷ at 35 swap-h2-s1
  ∷ at 41 swap-h1-s
  ∷ at 40 swap-s1-s
  ∷ []) E.refl

C15-part37 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • S • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S • H • CZ ↑ • S ↑ • S ↑ ↑ • H ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ • S ↑ • S • S ↑ • H ↑ ↑ • S ↑ • H ↑ • S ↑ • S • S ↑ • H ↑ • S ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S ≈ ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • S • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S • S ↑ • CZ • H ↑ • S ↑ • S • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • H • H ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ • CZ ↑ • H ↑ • S • H ↑ ↑ • S ↑ • S ↑ • S ↑ • S • S ↑ • H ↑ • S ↑ • S ↑ • H ↑ • S ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S
C15-part37 = prove
  (ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • S • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S • H • CZ ↑ • S ↑ • S ↑ ↑ • H ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ • S ↑ • S • S ↑ • H ↑ ↑ • S ↑ • H ↑ • S ↑ • S • S ↑ • H ↑ • S ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S)
  (ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • S • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S • S ↑ • CZ • H ↑ • S ↑ • S • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • H • H ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ • CZ ↑ • H ↑ • S • H ↑ ↑ • S ↑ • S ↑ • S ↑ • S • S ↑ • H ↑ • S ↑ • S ↑ • H ↑ • S ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S)
  ( at 39 swap-s1-s
  ∷ at 38 swap-h1-s
  ∷ at 37 swap-s1-s
  ∷ at 25 (rise B3)
  ∷ at 5 (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • H ↑ • S ↑ • H ↑ • S • CZ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • S • H))
  ∷ at 13 (rise U)
  ∷ at 6 (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ))
  ∷ at 20 swap-s1-s
  ∷ at 28 swap-h2-s
  ∷ at 27 swap-h1-s
  ∷ at 26 swap-c1-s
  ∷ at 25 swap-h2-s
  ∷ at 21 (rev C6)
  ∷ at 19 swap-s1-s
  ∷ at 20 (rev C6)
  ∷ at 18 swap-s1-s
  ∷ at 19 (rev C6)
  ∷ at 17 swap-h1-s
  ∷ at 16 swap-s1-s
  ∷ at 15 swap-s1-s
  ∷ at 14 swap-s1-s
  ∷ at 13 C7
  ∷ at 14 C6
  ∷ at 15 C6
  ∷ at 24 swap-s1-s
  ∷ at 23 swap-h1-s
  ∷ at 22 swap-s1-s
  ∷ at 21 swap-s1-s
  ∷ at 20 swap-s1-s
  ∷ at 16 C6
  ∷ at 17 C10
  ∷ at 7 (central 7 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • S • S ↑ • S ↑ • S ↑))
  ∷ at 0 C1
  ∷ at 42 swap-s1-s
  ∷ at 41 swap-s1-s
  ∷ at 44 swap-s1-h2
  ∷ at 43 swap-s1-h2
  ∷ at 42 swap-s1-h2
  ∷ []) E.refl

C15-part38 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • S • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S • S ↑ • CZ • H ↑ • S ↑ • S • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • H • H ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ • CZ ↑ • H ↑ • S • H ↑ ↑ • S ↑ • S ↑ • S ↑ • S • S ↑ • H ↑ • S ↑ • S ↑ • H ↑ • S ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S ≈ ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • S • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S • CZ • S • H ↑ ↑ • CZ ↑ • S ↑ • H • S • S ↑ • S ↑ • S ↑ • H ↑ • S • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ • S ↑ • H ↑ • S ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S
C15-part38 = prove
  (ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • S • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S • S ↑ • CZ • H ↑ • S ↑ • S • S ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • H • H ↑ • S ↑ • S ↑ • S ↑ ↑ • H ↑ • CZ ↑ • H ↑ • S • H ↑ ↑ • S ↑ • S ↑ • S ↑ • S • S ↑ • H ↑ • S ↑ • S ↑ • H ↑ • S ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S)
  (ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • S • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S • CZ • S • H ↑ ↑ • CZ ↑ • S ↑ • H • S • S ↑ • S ↑ • S ↑ • H ↑ • S • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ • S ↑ • H ↑ • S ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S)
  ( at 46 swap-s-s1
  ∷ at 47 swap-s-h1
  ∷ at 43 (rise C3)
  ∷ at 40 swap-h1-s
  ∷ at 41 swap-h1-h2
  ∷ at 42 (rise C2)
  ∷ at 31 swap-h1-h2
  ∷ at 33 swap-h-h1
  ∷ at 39 swap-c1-s
  ∷ at 38 swap-h1-s
  ∷ at 37 swap-s2-s
  ∷ at 36 swap-s1-s
  ∷ at 35 swap-s1-s
  ∷ at 38 swap-s2-h1
  ∷ at 41 swap-h2-s
  ∷ at 40 swap-c1-s
  ∷ at 39 swap-s2-s
  ∷ at 32 (rise C2)
  ∷ at 23 swap-s-s1
  ∷ at 24 swap-s-s1
  ∷ at 25 swap-s-s1
  ∷ at 26 swap-s-h1
  ∷ at 22 (rise C3)
  ∷ at 21 (rise C2)
  ∷ at 22 swap-s1-h2
  ∷ at 25 swap-h2-h
  ∷ at 26 swap-h2-s
  ∷ at 27 swap-h2-s1
  ∷ at 28 swap-h2-s1
  ∷ at 29 swap-h2-h1
  ∷ at 30 swap-h2-s
  ∷ at 23 (rev (rise C7))
  ∷ at 19 (rev C6)
  ∷ at 20 swap-s1-s
  ∷ at 21 swap-s1-h2
  ∷ at 24 swap-s1-h
  ∷ at 25 swap-s1-s
  ∷ at 22 (rev (rise C7))
  ∷ []) E.refl

C15-part39 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • S • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S • CZ • S • H ↑ ↑ • CZ ↑ • S ↑ • H • S • S ↑ • S ↑ • S ↑ • H ↑ • S • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ • S ↑ • H ↑ • S ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S ≈ ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • S • S • CZ • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • H ↑ • H ↑ ↑ • S ↑ • S • S ↑ • H ↑ • S ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • S • CZ ↑ • H • H ↑ • S • H ↑ ↑
C15-part39 = prove
  (ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • S • S ↑ • S ↑ • S ↑ • S ↑ • H ↑ • S • CZ • S • H ↑ ↑ • CZ ↑ • S ↑ • H • S • S ↑ • S ↑ • S ↑ • H ↑ • S • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ • S ↑ • H ↑ • S ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S)
  (ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • S • S • CZ • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • H ↑ • H ↑ ↑ • S ↑ • S • S ↑ • H ↑ • S ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • S • CZ ↑ • H • H ↑ • S • H ↑ ↑)
  ( at 23 swap-s1-h
  ∷ at 24 swap-s1-s
  ∷ at 25 (rise C3)
  ∷ at 13 (rise C3)
  ∷ at 12 swap-s-h1
  ∷ at 12 (rev C5)
  ∷ at 28 (rev (rise C2))
  ∷ at 24 swap-s-h2
  ∷ at 25 swap-s-s2
  ∷ at 26 swap-s-c1
  ∷ at 27 swap-s-h1
  ∷ at 28 swap-s-h1
  ∷ at 29 swap-s-h2
  ∷ at 30 swap-s-s1
  ∷ at 31 swap-s-s1
  ∷ at 32 swap-s-h1
  ∷ at 33 swap-s-s1
  ∷ at 34 (rev C7)
  ∷ at 35 swap-s-h1
  ∷ at 36 swap-s-c1
  ∷ at 37 swap-s-h2
  ∷ at 38 swap-s-c1
  ∷ at 39 swap-s-h1
  ∷ at 40 swap-s-c1
  ∷ at 41 swap-s-h1
  ∷ at 46 swap-h1-h
  ∷ at 45 swap-h2-h
  ∷ at 46 swap-h2-h1
  ∷ at 47 swap-h2-s
  ∷ at 42 (rev C7)
  ∷ at 22 swap-s-h1
  ∷ at 23 swap-s-h2
  ∷ at 24 swap-s-s2
  ∷ at 25 swap-s-c1
  ∷ at 26 swap-s-h1
  ∷ at 27 swap-s-h1
  ∷ at 28 swap-s-h2
  ∷ at 29 swap-s-s1
  ∷ []) E.refl

C15-part40 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • S • S • CZ • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • H ↑ • H ↑ ↑ • S ↑ • S • S ↑ • H ↑ • S ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • S • CZ ↑ • H • H ↑ • S • H ↑ ↑ ≈ ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • H ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ • S ↑ • H ↑ • CZ • S ↑ • S • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • S • CZ • CZ ↑ • H • H ↑ • S • H ↑ ↑
C15-part40 = prove
  (ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • S • S • CZ • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • H ↑ • H ↑ ↑ • S ↑ • S • S ↑ • H ↑ • S ↑ • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • S • CZ ↑ • H • H ↑ • S • H ↑ ↑)
  (ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • H ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ • S ↑ • H ↑ • CZ • S ↑ • S • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • S • CZ • CZ ↑ • H • H ↑ • S • H ↑ ↑)
  ( at 30 swap-s-s1
  ∷ at 31 swap-s-h1
  ∷ at 32 swap-s-s1
  ∷ at 33 (rev C7)
  ∷ at 34 swap-s-h1
  ∷ at 35 swap-s-c1
  ∷ at 36 swap-s-h2
  ∷ at 37 swap-s-c1
  ∷ at 38 swap-s-h1
  ∷ at 39 swap-s-c1
  ∷ at 40 swap-s-h1
  ∷ at 43 swap-s-c1
  ∷ at 45 swap-h-h1
  ∷ at 44 swap-s-h1
  ∷ at 47 swap-s-h2
  ∷ at 46 swap-h-h2
  ∷ at 41 (rev C7)
  ∷ at 24 (rev (rise C6))
  ∷ at 32 (rev C6)
  ∷ at 16 (rev C7)
  ∷ at 15 (rev C7)
  ∷ at 25 swap-s2-h1
  ∷ at 26 swap-s2-h1
  ∷ at 25 (rev (rise (rise C2)))
  ∷ at 43 C7
  ∷ at 46 swap-h1-s
  ∷ at 45 swap-c1-s
  ∷ at 48 swap-h2-h
  ∷ at 47 swap-h1-h
  ∷ at 49 swap-h2-s
  ∷ at 44 C7
  ∷ at 42 swap-h1-s
  ∷ at 41 swap-c1-s
  ∷ at 40 swap-h1-s
  ∷ at 39 swap-c1-s
  ∷ at 38 swap-h2-s
  ∷ at 37 swap-c1-s
  ∷ at 36 swap-h1-s
  ∷ []) E.refl

C15-part41 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • H ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ • S ↑ • H ↑ • CZ • S ↑ • S • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • S • CZ • CZ ↑ • H • H ↑ • S • H ↑ ↑ ≈ ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ • H ↑ ↑ • H ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S
C15-part41 = prove
  (ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • H ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ • S ↑ • H ↑ • CZ • S ↑ • S • H ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ ↑ • H ↑ • S • CZ • CZ ↑ • H • H ↑ • S • H ↑ ↑)
  (ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ • H ↑ ↑ • H ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S)
  ( at 35 swap-s1-s
  ∷ at 43 swap-h1-s
  ∷ at 42 swap-c1-s
  ∷ at 41 swap-h1-s
  ∷ at 40 swap-c1-s
  ∷ at 39 swap-h2-s
  ∷ at 38 swap-c1-s
  ∷ at 37 swap-h1-s
  ∷ at 36 swap-s1-s
  ∷ at 34 C7
  ∷ at 35 C7
  ∷ at 28 swap-h1-s2
  ∷ at 29 swap-h1-h2
  ∷ at 33 swap-h1-s
  ∷ at 32 swap-s1-s
  ∷ at 34 swap-h1-s
  ∷ at 30 (rev C8)
  ∷ at 47 swap-s-h2
  ∷ at 46 swap-h1-h2
  ∷ at 45 swap-h-h2
  ∷ at 46 swap-h-h1
  ∷ at 37 (rise C10)
  ∷ at 6 (central 7 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ ↑ • H ↑ • S ↑ ↑ • H ↑ ↑ • CZ • H ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑))
  ∷ at 0 C1
  ∷ at 25 swap-h2-h1
  ∷ at 35 swap-h1-s2
  ∷ at 34 swap-s1-s2
  ∷ at 33 swap-h1-s2
  ∷ at 32 swap-s1-s2
  ∷ at 31 swap-s1-s2
  ∷ at 30 swap-h1-s2
  ∷ at 29 swap-c-s2
  ∷ at 36 swap-h1-h2
  ∷ at 35 swap-s1-h2
  ∷ at 34 swap-h1-h2
  ∷ at 33 swap-s1-h2
  ∷ at 32 swap-s1-h2
  ∷ at 31 swap-h1-h2
  ∷ []) E.refl

C15-part42 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ • H ↑ ↑ • H ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S ≈ ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ • CZ • S ↑ • H ↑ • S ↑ • CZ ↑ • H ↑ • S ↑ • S ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S
C15-part42 = prove
  (ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • CZ • H ↑ ↑ • H ↑ • S ↑ • S ↑ • H ↑ • S ↑ • H ↑ • S ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S)
  (ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ • CZ • S ↑ • H ↑ • S ↑ • CZ ↑ • H ↑ • S ↑ • S ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S)
  ( at 30 swap-c-h2
  ∷ at 38 swap-s1-s2
  ∷ at 37 swap-h1-s2
  ∷ at 36 swap-s1-s2
  ∷ at 35 swap-h1-s2
  ∷ at 34 swap-s1-s2
  ∷ at 33 swap-s1-s2
  ∷ at 32 swap-h1-s2
  ∷ at 31 swap-c-s2
  ∷ at 26 (rise (rise C4))
  ∷ at 5 (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑))
  ∷ at 31 (rise U)
  ∷ at 6 (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • H ↑ • S ↑ • S ↑))
  ∷ at 42 swap-s2-h1
  ∷ at 41 swap-h2-h1
  ∷ at 36 (rise C3)
  ∷ at 29 (rev (rise C3))
  ∷ at 6 (rev (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • S ↑)))
  ∷ at 29 (rev (rise U))
  ∷ at 26 (rev (rise (rise C3)))
  ∷ at 29 swap-s2-h1
  ∷ at 28 swap-s2-h1
  ∷ at 30 swap-s2-c
  ∷ at 29 swap-s2-c
  ∷ at 31 swap-s2-s1
  ∷ at 30 swap-s2-s1
  ∷ at 32 swap-s2-h1
  ∷ at 31 swap-s2-h1
  ∷ at 33 swap-s2-s1
  ∷ at 32 swap-s2-s1
  ∷ at 34 swap-s2-h1
  ∷ at 33 swap-s2-h1
  ∷ at 35 swap-s2-s1
  ∷ at 34 swap-s2-s1
  ∷ at 36 swap-s2-s1
  ∷ at 35 swap-s2-s1
  ∷ at 33 (rev (rise C9))
  ∷ at 37 (rise C2)
  ∷ []) E.refl

C15-part43 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ • CZ • S ↑ • H ↑ • S ↑ • CZ ↑ • H ↑ • S ↑ • S ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S ≈ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ • H ↑ • S ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S
C15-part43 = prove
  (ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ • CZ • S ↑ • H ↑ • S ↑ • CZ ↑ • H ↑ • S ↑ • S ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S)
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ • H ↑ • S ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S)
  ( at 0 (rev C1)
  ∷ at 35 swap-s2-h1
  ∷ at 36 swap-s2-c
  ∷ at 37 swap-s2-s1
  ∷ at 38 swap-s2-h1
  ∷ at 39 swap-s2-s1
  ∷ at 44 swap-s1-h2
  ∷ at 45 swap-s1-s2
  ∷ at 7 (rev (central 7 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • H ↑ • CZ)))
  ∷ at 30 (rev (rise C11))
  ∷ at 31 (rev (rise C3))
  ∷ at 27 swap-s2-h1
  ∷ at 28 swap-s2-c
  ∷ at 27 (rev (rise (rise C2)))
  ∷ at 28 swap-h2-h1
  ∷ at 29 swap-h2-c
  ∷ at 28 (rev (rise (rise C3)))
  ∷ at 31 swap-s2-h1
  ∷ at 30 swap-s2-h1
  ∷ at 32 swap-s2-c
  ∷ at 31 swap-s2-c
  ∷ at 30 (rev (rise (rise C2)))
  ∷ at 37 (rev (rise C6))
  ∷ at 38 swap-s2-s1
  ∷ at 37 (rise C7)
  ∷ at 39 swap-s2-s1
  ∷ at 38 (rise C7)
  ∷ at 31 swap-h2-h1
  ∷ at 32 swap-h2-c
  ∷ at 36 swap-h2-s1
  ∷ at 35 swap-s2-s1
  ∷ at 37 swap-h2-s1
  ∷ at 33 (rev (rise C8))
  ∷ at 44 swap-s2-s1
  ∷ at 43 swap-h2-s1
  ∷ at 42 (rise C7)
  ∷ at 38 swap-s2-s1
  ∷ at 37 swap-h2-s1
  ∷ []) E.refl

C15-part44 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ • H ↑ • S ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S ≈ CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • H • S • CZ ↑ • H ↑ • H ↑ ↑
C15-part44 = prove
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ • H ↑ • S ↑ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • H • S)
  (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • H • S • CZ ↑ • H ↑ • H ↑ ↑)
  ( at 36 swap-s2-s1
  ∷ at 39 swap-s2-s1
  ∷ at 38 swap-h2-s1
  ∷ at 37 swap-s2-s1
  ∷ at 40 swap-s2-h1
  ∷ at 39 swap-h2-h1
  ∷ at 38 swap-s2-h1
  ∷ at 41 swap-s2-s1
  ∷ at 51 swap-h1-h
  ∷ at 50 swap-h2-h
  ∷ at 49 swap-c1-h
  ∷ at 52 swap-h1-s
  ∷ at 51 swap-h2-s
  ∷ at 50 swap-c1-s
  ∷ at 52 swap-h2-h1
  ∷ at 0 (rev (central 7 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ • S ↑ • H ↑)))
  ∷ at 32 (rev (rise C10))
  ∷ at 28 swap-s2-s1
  ∷ at 27 swap-h2-s1
  ∷ at 26 (rise C7)
  ∷ at 29 swap-s2-s1
  ∷ at 28 swap-h2-s1
  ∷ at 30 swap-s2-h1
  ∷ at 29 swap-h2-h1
  ∷ at 27 (rise C7)
  ∷ at 23 swap-h2-h1
  ∷ at 22 swap-s2-h1
  ∷ at 21 swap-s2-h1
  ∷ at 20 swap-h2-h1
  ∷ at 24 swap-h2-c
  ∷ at 23 swap-s2-c
  ∷ at 22 swap-s2-c
  ∷ at 21 swap-h2-c
  ∷ at 25 swap-h2-s1
  ∷ at 24 swap-s2-s1
  ∷ at 26 swap-h2-s1
  ∷ at 22 (rev (rise C8))
  ∷ at 32 (rise C5)
  ∷ []) E.refl

C15-part45 : (₃₊ n) ⊢ CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • H • S • CZ ↑ • H ↑ • H ↑ ↑ ≈ ω • ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ ↑ • CZ • H • S • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑
C15-part45 = prove
  (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • H ↑ • H ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • H • S • CZ ↑ • H ↑ • H ↑ ↑)
  (ω • ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ ↑ • CZ • H • S • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑)
  ( at 27 swap-h1-h2
  ∷ at 26 (rise (rise C2))
  ∷ at 30 (rev (rise (rise C3)))
  ∷ at 33 swap-s2-h1
  ∷ at 32 swap-s2-h1
  ∷ at 31 swap-s2-h1
  ∷ at 30 swap-s2-h1
  ∷ at 29 swap-h2-h1
  ∷ at 34 swap-s2-c
  ∷ at 33 swap-s2-c
  ∷ at 32 swap-s2-c
  ∷ at 31 swap-s2-c
  ∷ at 30 swap-h2-c
  ∷ at 35 swap-s2-h
  ∷ at 34 swap-s2-h
  ∷ at 33 swap-s2-h
  ∷ at 32 swap-s2-h
  ∷ at 31 swap-h2-h
  ∷ at 36 swap-s2-s
  ∷ at 35 swap-s2-s
  ∷ at 34 swap-s2-s
  ∷ at 33 swap-s2-s
  ∷ at 32 swap-h2-s
  ∷ at 27 (rev (rise C6))
  ∷ at 25 swap-s2-h1
  ∷ at 28 swap-s2-h1
  ∷ at 29 swap-s2-c
  ∷ at 30 swap-s2-h
  ∷ at 31 swap-s2-s
  ∷ at 26 (rev (rise C6))
  ∷ at 24 swap-s2-h1
  ∷ at 27 swap-s2-h1
  ∷ at 28 swap-s2-c
  ∷ at 29 swap-s2-h
  ∷ at 30 swap-s2-s
  ∷ at 25 (rev (rise C6))
  ∷ at 0 (rev C1)
  ∷ at 34 swap-s2-h1
  ∷ []) E.refl

C15-part46 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ ↑ • CZ • H • S • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ ≈ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • S • CZ • H ↑ • CZ • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H • S • S ↑ ↑ • H ↑ ↑ • CZ ↑ • S ↑ ↑ • H ↑ • H ↑ ↑
C15-part46 = prove
  (ω • ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ ↑ • CZ • H • S • S ↑ ↑ • S ↑ ↑ • H ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑)
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • S • CZ • H ↑ • CZ • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H • S • S ↑ ↑ • H ↑ ↑ • CZ ↑ • S ↑ ↑ • H ↑ • H ↑ ↑)
  ( at 35 swap-s2-c
  ∷ at 36 swap-s2-h
  ∷ at 37 swap-s2-s
  ∷ at 7 (rev (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H ↑ • CZ • S • S • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ • CZ • H • S)))
  ∷ at 37 (rev (rise (rise U)))
  ∷ at 40 (rev (rise C6))
  ∷ at 16 C7
  ∷ at 17 C7
  ∷ at 15 swap-h1-s
  ∷ at 14 C7
  ∷ at 16 swap-h1-s
  ∷ at 15 C7
  ∷ at 36 swap-s-h2
  ∷ at 35 swap-h-h2
  ∷ at 36 (rev C14)
  ∷ at 35 swap-h2-c
  ∷ at 36 swap-h2-h1
  ∷ at 40 swap-h1-h2
  ∷ at 44 swap-h1-h2
  ∷ at 43 swap-c-h2
  ∷ at 34 C5
  ∷ at 33 (rise C2)
  ∷ at 36 swap-h2-h1
  ∷ at 43 swap-h1-h2
  ∷ at 47 swap-h1-h2
  ∷ at 46 swap-c-h2
  ∷ at 33 (rise (rise C2))
  ∷ at 41 swap-h2-h1
  ∷ at 48 swap-h1-h2
  ∷ at 32 (rise C5)
  ∷ at 39 swap-h1-h2
  ∷ at 31 (rise C2)
  ∷ at 33 swap-h2-c
  ∷ at 34 swap-h2-h1
  ∷ at 37 swap-h2-h1
  ∷ at 30 (rise (rise C2))
  ∷ at 42 swap-h2-h1
  ∷ at 29 (rise C5)
  ∷ []) E.refl

C15-part47 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • S • CZ • H ↑ • CZ • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H • S • S ↑ ↑ • H ↑ ↑ • CZ ↑ • S ↑ ↑ • H ↑ • H ↑ ↑ ≈ ω • ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • S • CZ • H ↑ • CZ • H ↑ ↑ • S • H ↑ ↑ • H • CZ • H ↑ • CZ ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H • H ↑ • S • S ↑ • S ↑ • S ↑ ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑
C15-part47 = prove
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • S • CZ • H ↑ • CZ • S • H ↑ ↑ • CZ ↑ • H • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H • S • S ↑ ↑ • H ↑ ↑ • CZ ↑ • S ↑ ↑ • H ↑ • H ↑ ↑)
  (ω • ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • S • CZ • H ↑ • CZ • H ↑ ↑ • S • H ↑ ↑ • H • CZ • H ↑ • CZ ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H • H ↑ • S • S ↑ • S ↑ • S ↑ ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑)
  ( at 28 C5
  ∷ at 27 (rise C2)
  ∷ at 26 (rise (rise C2))
  ∷ at 25 (rise C5)
  ∷ at 24 swap-h2-h1
  ∷ at 23 (rise C2)
  ∷ at 19 swap-s-h2
  ∷ at 20 swap-s-c1
  ∷ at 22 swap-h-h2
  ∷ at 21 swap-s-h2
  ∷ at 23 swap-h-h2
  ∷ at 22 swap-s-h2
  ∷ at 24 swap-h-c1
  ∷ at 23 swap-s-c1
  ∷ at 25 swap-h-h2
  ∷ at 21 (rise (rise C2))
  ∷ at 20 (rise C5)
  ∷ at 33 (rise C6)
  ∷ at 28 swap-c1-h
  ∷ at 29 swap-c1-s
  ∷ at 30 (rise B2)
  ∷ at 37 (rev (rise (rise C3)))
  ∷ at 27 swap-h2-h
  ∷ at 28 swap-h2-s
  ∷ at 30 swap-s2-s1
  ∷ at 29 swap-h2-s1
  ∷ at 32 swap-h2-s1
  ∷ at 31 swap-s2-s1
  ∷ at 30 swap-h2-s1
  ∷ at 35 swap-s1-h2
  ∷ at 36 swap-s1-s2
  ∷ at 37 swap-s1-s2
  ∷ at 31 (rise (rise C4))
  ∷ at 7 (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • S • CZ • H ↑ • CZ • H ↑ ↑ • S • H ↑ ↑ • H • CZ • H ↑ • CZ ↑ • H ↑ • H • S • S ↑ • S ↑))
  ∷ at 0 C1
  ∷ at 19 swap-h1-h
  ∷ at 19 (rev (rise C3))
  ∷ at 0 (rev C1)
  ∷ []) E.refl

C15-part48 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • S • CZ • H ↑ • CZ • H ↑ ↑ • S • H ↑ ↑ • H • CZ • H ↑ • CZ ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H • H ↑ • S • S ↑ • S ↑ • S ↑ ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑ ≈ CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • CZ • S • H ↑ • CZ • S • H • CZ • H • S • S ↑ • S ↑ • S ↑ ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ • CZ ↑ • H ↑
C15-part48 = prove
  (ω • ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • S • CZ • H ↑ • CZ • H ↑ ↑ • S • H ↑ ↑ • H • CZ • H ↑ • CZ ↑ • S ↑ • S ↑ • S ↑ • S ↑ • H • H ↑ • S • S ↑ • S ↑ • S ↑ ↑ • S ↑ • S ↑ ↑ • S ↑ ↑ • CZ ↑ • H ↑)
  (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • CZ • S • H ↑ • CZ • S • H • CZ • H • S • S ↑ • S ↑ • S ↑ ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ • CZ ↑ • H ↑)
  ( at 30 swap-s1-h
  ∷ at 29 swap-s1-h
  ∷ at 28 swap-s1-h
  ∷ at 33 swap-s-s1
  ∷ at 34 swap-s-s1
  ∷ at 36 swap-s2-s1
  ∷ at 35 swap-s-s1
  ∷ at 7 (rev (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • S • CZ • H ↑ • CZ • H ↑ ↑ • S • H ↑ ↑ • H • CZ • H ↑ • CZ ↑ • S ↑ • H)))
  ∷ at 28 (rev (rise U))
  ∷ at 26 swap-s1-h
  ∷ at 25 swap-c1-h
  ∷ at 31 swap-s-s2
  ∷ at 30 swap-h1-s2
  ∷ at 29 swap-s1-s2
  ∷ at 28 swap-h1-s2
  ∷ at 32 swap-s-s2
  ∷ at 31 swap-h1-s2
  ∷ at 33 swap-s-s2
  ∷ at 32 swap-h1-s2
  ∷ at 34 swap-s-c1
  ∷ at 35 swap-s-h1
  ∷ at 26 (rise B3)
  ∷ at 7 (central 1 (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • S • CZ • H ↑ • CZ • H ↑ ↑ • S • H ↑ ↑ • H • CZ • H ↑ • H))
  ∷ at 0 C1
  ∷ at 13 swap-s-h2
  ∷ at 12 (rise (rise C2))
  ∷ at 16 swap-h-h1
  ∷ at 26 swap-h1-s
  ∷ at 25 swap-c1-s
  ∷ at 24 swap-s1-s
  ∷ at 23 swap-h1-s
  ∷ at 22 swap-c1-s
  ∷ at 21 swap-h1-s
  ∷ at 20 swap-s2-s
  ∷ at 19 swap-s1-s
  ∷ at 18 swap-s1-s
  ∷ at 15 (rise C2)
  ∷ at 8 (rev C7)
  ∷ []) E.refl

C15-part49 : (₃₊ n) ⊢ CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • CZ • S • H ↑ • CZ • S • H • CZ • H • S • S ↑ • S ↑ • S ↑ ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ • CZ ↑ • H ↑ ≈ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • H ↑ • S • H • S • CZ ↑ • H • S
C15-part49 = prove
  (CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • S • CZ • S • H ↑ • CZ • S • H • CZ • H • S • S ↑ • S ↑ • S ↑ ↑ • H ↑ • CZ ↑ • H ↑ • S ↑ • CZ ↑ • H ↑)
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • H ↑ • S • H • S • CZ ↑ • H • S)
  ( at 9 swap-s-h1
  ∷ at 6 C7
  ∷ at 7 C5
  ∷ at 6 swap-s-h1
  ∷ at 5 (rise C2)
  ∷ at 15 swap-s2-h1
  ∷ at 16 (rev (rise C6))
  ∷ at 17 swap-s2-h1
  ∷ at 18 swap-s2-s1
  ∷ at 19 (rev (rise C6))
  ∷ at 20 swap-s2-h1
  ∷ at 18 (rev (rise C7))
  ∷ at 20 swap-h1-s2
  ∷ at 18 (rev (rise K1))
  ∷ at 7 C7
  ∷ at 8 C11
  ∷ at 0 (central 7 (CZ ↑ • H • H ↑ • CZ • H • S • S • S))
  ∷ at 35 (rise C2)
  ∷ at 28 (rise C2)
  ∷ at 27 (rise C5)
  ∷ at 26 (rise C2)
  ∷ at 18 (rev C6)
  ∷ at 19 swap-s1-h
  ∷ at 20 swap-s1-s
  ∷ at 21 swap-s1-h
  ∷ at 22 swap-s1-s
  ∷ at 23 (rise C3)
  ∷ at 12 C3
  ∷ at 11 C2
  ∷ at 16 swap-s-h1
  ∷ at 15 swap-h-h1
  ∷ at 14 swap-s-h1
  ∷ at 11 (rev C7)
  ∷ at 13 swap-h-h1
  ∷ at 12 swap-s-h1
  ∷ at 10 C5
  ∷ at 15 swap-s-c1
  ∷ at 14 swap-h-c1
  ∷ []) E.refl

C15-part50 : (₃₊ n) ⊢ ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • H ↑ • S • H • S • CZ ↑ • H • S ≈ ε
C15-part50 = prove
  (ω • ω • ω • ω • ω • ω • ω • CZ ↑ • H • H ↑ • H ↑ • S • H • S • CZ ↑ • H • S)
  (ε)
  ( at 13 swap-s-c1
  ∷ at 12 swap-h-c1
  ∷ at 11 swap-s-c1
  ∷ at 9 (rise C2)
  ∷ at 8 swap-h-c1
  ∷ at 7 (rise C5)
  ∷ at 7 C4
  ∷ at 0 C1
  ∷ []) E.refl

C15-proof : (₃₊ n) ⊢ CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ • CZ ↑ • H • H ↑ • CZ • H • H ↑ • CZ ≈ ε
C15-proof = (P.trans (P.trans (P.trans (P.trans (P.trans C15-part1 (P.trans C15-part2 C15-part3)) (P.trans C15-part4 (P.trans C15-part5 C15-part6))) (P.trans (P.trans C15-part7 (P.trans C15-part8 C15-part9)) (P.trans C15-part10 (P.trans C15-part11 C15-part12)))) (P.trans (P.trans (P.trans C15-part13 (P.trans C15-part14 C15-part15)) (P.trans C15-part16 (P.trans C15-part17 C15-part18))) (P.trans (P.trans C15-part19 (P.trans C15-part20 C15-part21)) (P.trans (P.trans C15-part22 C15-part23) (P.trans C15-part24 C15-part25))))) (P.trans (P.trans (P.trans (P.trans C15-part26 (P.trans C15-part27 C15-part28)) (P.trans C15-part29 (P.trans C15-part30 C15-part31))) (P.trans (P.trans C15-part32 (P.trans C15-part33 C15-part34)) (P.trans C15-part35 (P.trans C15-part36 C15-part37)))) (P.trans (P.trans (P.trans C15-part38 (P.trans C15-part39 C15-part40)) (P.trans C15-part41 (P.trans C15-part42 C15-part43))) (P.trans (P.trans C15-part44 (P.trans C15-part45 C15-part46)) (P.trans (P.trans C15-part47 C15-part48) (P.trans C15-part49 C15-part50))))))

C15 : Law (₃₊ n)
C15 = pack C15-proof

C13-part1 : (₃₊ n) ⊢ CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • H • CZ ↑ ≈ H • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ ↑
C13-part1 = prove
  (CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • H • CZ ↑)
  (H • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ ↑)
  ( at 5 (rev (rise (rise C2)))
  ∷ at 6 swap-h2-h1
  ∷ at 7 swap-h2-c
  ∷ at 8 swap-h2-h1
  ∷ at 12 swap-h2-h
  ∷ at 11 swap-h1-h
  ∷ at 12 swap-h1-h2
  ∷ at 8 (rev C14)
  ∷ at 12 swap-h1-h2
  ∷ at 16 swap-h1-h2
  ∷ at 15 swap-c-h2
  ∷ at 7 C5
  ∷ at 6 (rise C2)
  ∷ at 8 swap-h2-h1
  ∷ at 5 (rise (rise C2))
  ∷ at 3 swap-c1-h
  ∷ at 4 (rise C5)
  ∷ at 2 swap-h2-h
  ∷ at 4 swap-h1-h2
  ∷ at 3 (rise (rise C2))
  ∷ at 1 swap-h1-h
  ∷ at 2 (rise C2)
  ∷ at 1 swap-h-c1
  ∷ at 0 (rise C5)
  ∷ at 19 swap-h2-h1
  ∷ at 18 swap-h-h1
  ∷ at 11 (rise J)
  ∷ at 9 swap-h1-h2
  ∷ at 8 swap-c-h2
  ∷ at 10 swap-h1-h2
  ∷ at 9 swap-c-h2
  ∷ at 19 swap-h-h2
  ∷ at 20 swap-h-c1
  ∷ at 8 (rise (rise C2))
  ∷ at 18 swap-c1-h
  ∷ at 17 swap-h2-h
  ∷ at 16 swap-c1-h
  ∷ at 15 swap-h2-h
  ∷ []) E.refl

C13-part2 : (₃₊ n) ⊢ H • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ ↑ ≈ H • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H • H ↑ ↑ • H ↑ ↑ • CZ ↑
C13-part2 = prove
  (H • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • H • H ↑ ↑ • CZ ↑ • H ↑ ↑ • CZ ↑)
  (H • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H • H ↑ ↑ • H ↑ ↑ • CZ ↑)
  ( at 14 swap-h1-h
  ∷ at 13 swap-c1-h
  ∷ at 12 swap-h2-h
  ∷ at 11 swap-h1-h
  ∷ at 10 swap-c1-h
  ∷ at 9 swap-h1-h
  ∷ at 9 (rev (rise C5))
  ∷ at 10 swap-c1-h
  ∷ at 10 (rev (rise (rise C2)))
  ∷ at 16 swap-h1-h2
  ∷ at 12 (rev (rise C2))
  ∷ at 11 swap-h2-h1
  ∷ at 13 swap-h1-h
  ∷ at 12 swap-h2-h
  ∷ at 12 (rev (rise C5))
  ∷ at 13 swap-c1-h
  ∷ at 15 swap-h2-h1
  ∷ at 13 (rev (rise (rise C2)))
  ∷ at 15 (rev (rise C2))
  ∷ at 14 swap-h2-h1
  ∷ at 16 swap-h1-h
  ∷ at 15 swap-h2-h
  ∷ at 15 (rev (rise C5))
  ∷ at 16 swap-c1-h
  ∷ at 18 swap-h2-h1
  ∷ at 26 swap-h2-h1
  ∷ at 29 swap-h1-h2
  ∷ at 17 (rise J)
  ∷ at 26 swap-h1-h2
  ∷ at 29 swap-h2-h1
  ∷ at 24 (rise C5)
  ∷ at 23 (rise (rise C2))
  ∷ at 22 (rise C2)
  ∷ at 23 swap-h1-h2
  ∷ at 21 (rise C5)
  ∷ at 20 (rise (rise C2))
  ∷ at 19 (rise C2)
  ∷ at 18 (rise C5)
  ∷ []) E.refl

C13-part3 : (₃₊ n) ⊢ H • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H • H ↑ ↑ • H ↑ ↑ • CZ ↑ ≈ H • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • H • CZ • CZ ↑ • CZ • H ↑ ↑ • H ↑ • CZ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H • H ↑ • CZ • H ↑ • H • CZ
C13-part3 = prove
  (H • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • CZ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H ↑ ↑ • H ↑ • CZ ↑ • H • H ↑ ↑ • H ↑ ↑ • CZ ↑)
  (H • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • H • CZ • CZ ↑ • CZ • H ↑ ↑ • H ↑ • CZ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H • H ↑ • CZ • H ↑ • H • CZ)
  ( at 17 (rise (rise C2))
  ∷ at 16 swap-h-c1
  ∷ at 15 (rise C5)
  ∷ at 14 swap-h1-h
  ∷ at 13 swap-h2-h
  ∷ at 12 swap-c1-h
  ∷ at 11 swap-h1-h
  ∷ at 10 swap-h2-h
  ∷ at 14 swap-h2-h1
  ∷ at 8 (rev C12)
  ∷ at 10 swap-h-h2
  ∷ at 9 swap-c-h2
  ∷ at 11 swap-h-h1
  ∷ at 12 swap-h-c1
  ∷ at 13 swap-h-h1
  ∷ at 14 swap-h-h2
  ∷ at 7 (rise C5)
  ∷ at 6 (rise (rise C2))
  ∷ at 10 swap-h2-h
  ∷ at 9 swap-h1-h
  ∷ at 8 swap-c1-h
  ∷ at 9 (rev C5)
  ∷ at 12 swap-h1-h2
  ∷ at 10 (rev C12)
  ∷ at 14 (rev C5)
  ∷ at 15 (rev C2)
  ∷ at 15 (rev (rise C2))
  ∷ at 16 swap-h1-h
  ∷ at 17 swap-h1-h
  ∷ at 17 (rev C5)
  ∷ at 19 swap-h-h1
  ∷ at 18 (rev C2)
  ∷ at 18 (rev (rise C2))
  ∷ at 19 swap-h1-h
  ∷ at 20 swap-h1-h
  ∷ at 20 (rev C5)
  ∷ at 15 swap-h1-h
  ∷ at 18 swap-h1-h
  ∷ []) E.refl

C13-part4 : (₃₊ n) ⊢ H • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • H • CZ • CZ ↑ • CZ • H ↑ ↑ • H ↑ • CZ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H • H ↑ • CZ • H ↑ • H • CZ ≈ CZ • H ↑ • H ↑ • CZ • H • H ↑ ↑ • CZ • H • H ↑ • CZ • H ↑ • H • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ • H ↑ • H • CZ
C13-part4 = prove
  (H • H ↑ ↑ • CZ • H ↑ • CZ ↑ • H ↑ • CZ • H ↑ • H • CZ • CZ ↑ • CZ • H ↑ ↑ • H ↑ • CZ • H • H ↑ • CZ • H • H ↑ • CZ • CZ • H • H ↑ • CZ • H ↑ • H • CZ)
  (CZ • H ↑ • H ↑ • CZ • H • H ↑ ↑ • CZ • H • H ↑ • CZ • H ↑ • H • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ • H ↑ • H • CZ)
  ( at 22 swap-h-h1
  ∷ at 13 (rev J)
  ∷ at 11 swap-c-h2
  ∷ at 17 swap-h-h1
  ∷ at 22 swap-h1-h
  ∷ at 25 swap-h1-h
  ∷ at 12 C5
  ∷ at 3 (rev C2)
  ∷ at 4 swap-h-h1
  ∷ at 5 (rev C5)
  ∷ at 6 (rev C2)
  ∷ at 6 (rev (rise C2))
  ∷ at 7 swap-h1-h
  ∷ at 8 swap-h1-h
  ∷ at 8 (rev C5)
  ∷ at 9 (rev (rise C2))
  ∷ at 11 (rev C2)
  ∷ at 10 swap-h1-h
  ∷ at 11 swap-h1-h
  ∷ at 14 swap-h-h1
  ∷ at 10 (rev (rise C5))
  ∷ at 11 swap-c1-h
  ∷ at 16 swap-h1-h
  ∷ at 19 swap-h-c1
  ∷ at 23 swap-h1-h
  ∷ at 27 swap-h2-h
  ∷ at 28 swap-h2-h1
  ∷ at 29 swap-h2-c
  ∷ at 31 swap-h1-h
  ∷ at 30 swap-h2-h
  ∷ at 31 swap-h2-h1
  ∷ at 32 swap-h2-c
  ∷ at 33 swap-h2-h
  ∷ at 39 swap-h-h1
  ∷ at 12 C15
  ∷ at 11 C2
  ∷ at 0 (rev C5)
  ∷ at 1 (rev (rise C2))
  ∷ []) E.refl

C13-part5 : (₃₊ n) ⊢ CZ • H ↑ • H ↑ • CZ • H • H ↑ ↑ • CZ • H • H ↑ • CZ • H ↑ • H • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ • H ↑ • H • CZ ≈ CZ • H • H ↑ • CZ • H • H ↑ • H ↑ ↑ • CZ • CZ • H • CZ ↑ • H ↑ • CZ • H • H ↑ • CZ • H ↑ ↑
C13-part5 = prove
  (CZ • H ↑ • H ↑ • CZ • H • H ↑ ↑ • CZ • H • H ↑ • CZ • H ↑ • H • CZ • H ↑ • CZ ↑ • H ↑ ↑ • CZ • H • H ↑ • CZ • H ↑ • H • CZ)
  (CZ • H • H ↑ • CZ • H • H ↑ • H ↑ ↑ • CZ • CZ • H • CZ ↑ • H ↑ • CZ • H • H ↑ • CZ • H ↑ ↑)
  ( at 1 (rev C2)
  ∷ at 2 swap-h-h1
  ∷ at 3 (rev C5)
  ∷ at 9 swap-h2-c
  ∷ at 10 swap-h2-h
  ∷ at 4 (rev (rise C2))
  ∷ at 4 (rev C2)
  ∷ at 5 swap-h-h1
  ∷ at 6 (rev C5)
  ∷ at 17 swap-h2-h1
  ∷ at 18 swap-h2-c
  ∷ at 20 swap-h1-h
  ∷ at 19 swap-h2-h
  ∷ at 20 swap-h2-h1
  ∷ at 21 swap-h2-c
  ∷ at 22 swap-h2-h1
  ∷ at 7 J
  ∷ at 14 C5
  ∷ at 14 swap-h-h1
  ∷ at 13 (rise C2)
  ∷ at 12 C2
  ∷ at 11 C5
  ∷ at 11 swap-h-h1
  ∷ at 10 (rise C2)
  ∷ at 9 C2
  ∷ at 8 C5
  ∷ at 7 (rise C2)
  ∷ at 9 swap-h2-c
  ∷ at 10 swap-h2-h
  ∷ at 11 swap-h2-h1
  ∷ at 12 swap-h2-c
  ∷ at 14 swap-h1-h
  ∷ at 13 swap-h2-h
  ∷ at 14 swap-h2-h1
  ∷ at 15 swap-h2-c
  ∷ at 8 C12
  ∷ at 6 swap-c-h2
  ∷ at 9 swap-c1-h
  ∷ []) E.refl

C13-part6 : (₃₊ n) ⊢ CZ • H • H ↑ • CZ • H • H ↑ • H ↑ ↑ • CZ • CZ • H • CZ ↑ • H ↑ • CZ • H • H ↑ • CZ • H ↑ ↑ ≈ CZ • H • H ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ • H • H ↑ • CZ • H ↑ ↑
C13-part6 = prove
  (CZ • H • H ↑ • CZ • H • H ↑ • H ↑ ↑ • CZ • CZ • H • CZ ↑ • H ↑ • CZ • H • H ↑ • CZ • H ↑ ↑)
  (CZ • H • H ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ • H • H ↑ • CZ • H ↑ ↑)
  ( at 7 C5
  ∷ at 6 swap-h2-h
  ∷ at 5 swap-h1-h
  ∷ at 4 C2
  ∷ []) E.refl

C13-proof : (₃₊ n) ⊢ CZ ↑ • H ↑ • H ↑ ↑ • CZ ↑ • H • H ↑ • CZ • H ↑ • CZ ↑ • H ↑ • H ↑ ↑ • H • CZ ↑ ≈ CZ • H • H ↑ • CZ • H ↑ • H ↑ ↑ • CZ ↑ • H ↑ • CZ • H • H ↑ • CZ • H ↑ ↑
C13-proof = (P.trans (P.trans C13-part1 (P.trans C13-part2 C13-part3)) (P.trans C13-part4 (P.trans C13-part5 C13-part6)))

C13 : Law (₃₊ n)
C13 = pack C13-proof
