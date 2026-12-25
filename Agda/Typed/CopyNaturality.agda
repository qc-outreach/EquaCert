{-# OPTIONS --safe #-}
-- The Category CNOT, Lemma B.3, using the source graph copy.
module Typed.CopyNaturality where

open import Typed.CNOT.Source
open import Typed.CNOT.SourceCopy
open import Typed.GraphInverse using (dagger ; dagger-cong ; involutive)
open import Typed.CNOT.Faithful using (_≋_)
open import Typed.CNOT.Sound using (correct ; sound)
open import Data.Product.Base using (proj₁)
open import Relation.Nullary using (¬_)
open C using (Circuit ; id ; box ; _▷_ ; _⊗_)

-- A failed U fails on both copies of the input. Otherwise both copies
-- of the output are the same register, in the same order.
copy-natural : (U : Circuit n m) →
  lift 0 (U ▷ copy m) ≋ lift 0 (copy n ▷ (U ⊗ U))
copy-natural {n} {m} U = proj₁ (correct (U ▷ copy m) (copy n ▷ (U ⊗ U))) agree
  where
    agree : (U ▷ copy m) ≃ (copy n ▷ (U ⊗ U))
    agree x rewrite copy-ok x | B.first x x | B.second x x with eval U x
    ... | nothing = refl
    ... | just y = copy-ok y

-- Apply naturality to the reverse circuit, then reverse the derivation.
-- This proves the dual law even when U has failed runs.
merge-natural : (U : Circuit n m) →
  lift 0 (merge n ▷ U) ≋ lift 0 ((U ⊗ U) ▷ merge m)
merge-natural {n} {m} U with dagger-cong (dagger U ▷ copy n)
  (copy m ▷ (dagger U ⊗ dagger U)) (copy-natural (dagger U))
... | proof rewrite involutive U = proof

module Regression where
  copy-fails : eval (copy 1 ▷ (box assertion ⊗ box assertion)) (false ∷ []) ≡ nothing
  copy-fails = refl

  remove-one : eval (box assertion ▷ copy 0) (true ∷ []) ≡ just []
  remove-one = refl

  add-one : eval (copy 0 ▷ (box prep ⊗ box prep)) [] ≡ just (true ∷ true ∷ [])
  add-one = refl

  merge-different : eval ((box swap ⊗ box swap) ▷ merge 2)
                    (true ∷ false ∷ false ∷ true ∷ []) ≡ nothing
  merge-different = refl

  scalar : eval (merge 0 ▷ id) [] ≡ just []
  scalar = refl

  -- Both branches in the copy equation matter. On 01, swapping the
  -- first copy alone produces 10 / 01, not 10 / 10.
  both-needed : ¬ (lift 0 (box swap ▷ copy 2) ≋ lift 0 (copy 2 ▷ (box swap ⊗ id {2})))
  both-needed p with sound (box swap ▷ copy 2) (copy 2 ▷ (box swap ⊗ id {2}))
                       p (false ∷ true ∷ [])
  ... | ()
