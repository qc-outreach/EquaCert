{-# OPTIONS --safe #-}
-- The Category CNOT, Lemma C.22, in affine matrix coordinates.
-- The input is retained even if the affine map is not injective.
module Typed.CNOT.Graph where

open import Typed.CNOT.Source
open import Typed.CNOT.Row using (row ; row-ok)
open import Typed.CNOT.GraphSpec using (GraphCompiler ; verified ; module Acceptance)
import Typed.CNOT.Guards as G
open import Data.Vec.Base using (_++_)
open C using (Circuit ; id ; box ; _⊗_ ; _▷_)

private
  -- Carry the first wire past n inputs, leaving m later outputs alone.
  insert : ∀ n m → Circuit (suc (n + m)) (n + suc m)
  insert zero m = id
  insert (suc n) m = (box swap ⊗ id {n + m}) ▷ (id {1} ⊗ insert n m)

  insert-ok : ∀ {n m} b (xs : Bits n) (ys : Bits m) →
    eval (insert n m) (b ∷ (xs ++ ys)) ≡ just (xs ++ (b ∷ ys))
  insert-ok b [] ys = refl
  insert-ok {suc n} {m} b (a ∷ xs) ys =
    both-ok (id {1}) (insert n m) (a ∷ []) (b ∷ (xs ++ ys)) refl (insert-ok b xs ys)

  -- n + 0 reduces to n only after inspecting the input length.
  empty : ∀ n → Circuit n (n + 0)
  empty zero = id
  empty (suc n) = id {1} ⊗ empty n

  empty-ok : ∀ {n} (xs : Bits n) → eval (empty n) xs ≡ just (xs ++ [])
  empty-ok [] = refl
  empty-ok {suc n} (a ∷ xs) = both-ok (id {1}) (empty n) (a ∷ []) xs refl (empty-ok xs)

-- Compute the head row on a fresh output, then run the remaining rows on
-- the original inputs. Move the head past just those inputs to restore
-- the matrix row order. No row consumes another row's result.
graph : ∀ {n m} → Vec (A n) m → Circuit n (n + m)
graph {n} [] = empty n
graph {n} {suc m} (a ∷ rs) = row a ▷ (id {1} ⊗ graph rs) ▷ insert n m

graph-ok : ∀ {n m} (rs : Vec (A n) m) (x : Bits n) →
  eval (graph rs) x ≡ just (x ++ G.values n rs x)
graph-ok [] x = empty-ok x
graph-ok {n} (a ∷ rs) x rewrite row-ok a x
  | both-ok (id {1}) (graph rs) ((a ! x) ∷ []) x refl (graph-ok rs x)
  = insert-ok (a ! x) x (G.values n rs x)

solution : GraphCompiler
solution = verified graph graph-ok

module Checks = Acceptance solution
