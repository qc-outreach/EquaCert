{-# OPTIONS --safe #-}
module Typed.CNOT.Row where

open import Typed.CNOT.Source
open import Data.Bool.Properties using (xor-comm)
open C using (Circuit ; id ; box ; _⊗_ ; _▷_)

private
  -- Prepare zero by flipping a second one. The control is still one,
  -- so the assertion succeeds and leaves just the target.
  offset : Bool → Circuit 0 1
  offset true  = box prep
  offset false = box prep ⊗ box prep ▷ box cx ▷ box assertion ⊗ id {1}

-- Place the affine value before the unmodified input. The recursive
-- call computes the tail value on the second wire. If the leading
-- coefficient is one, add the first input bit before swapping.
row : ∀ {n} → A n → C.Circuit n (suc n)
row {zero}  (b ∷ []) = offset b
row {suc n} (false ∷ a) = id {1} ⊗ row a ▷ box swap ⊗ id {n}
row {suc n} (true  ∷ a) = id {1} ⊗ row a ▷ (box cx ▷ box swap) ⊗ id {n}

row-ok : ∀ {n} (a : A n) (x : Bits n) → eval (row a) x ≡ just ((a ! x) ∷ x)
row-ok (false ∷ []) [] = refl
row-ok (true  ∷ []) [] = refl
row-ok (false ∷ a) (b ∷ x) rewrite row-ok a x = refl
row-ok (true  ∷ a) (b ∷ x) rewrite row-ok a x | xor-comm (a ! x) b = refl
