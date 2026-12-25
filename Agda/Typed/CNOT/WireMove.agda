{-# OPTIONS --safe #-}
-- Adjacent-swap routing shared by the graph and block exchange circuits.
module Typed.CNOT.WireMove where

open import Typed.CNOT.Source
open import Data.Vec.Base using (_++_)
open C using (Circuit ; id ; box ; _⊗_ ; _▷_)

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
