{-# OPTIONS --safe #-}
-- Copy and partial merge as source circuits, with no extra generators.
module Typed.CNOT.SourceCopy where

open import Typed.CNOT.Source
open import Typed.AffineGraph using (graph ; graph-ok)
open import Typed.GraphInverse using (dagger ; reverse-ok ; only-on-graph ; left-inverse)
open import Typed.CNOT.Faithful using (_≋_)
open import Typed.CNOT.Sound using (dup-eval)
import Typed.CNOT.Evaluate as E
import Typed.CNOT.Guards as G
import Typed.CNOT.Rules as R
import Typed.CNOT.Check as Check
open import Data.Vec.Base using (_++_)
open import Relation.Binary.PropositionalEquality using (sym ; trans)
open C using (Circuit ; id ; _▷_)

-- The graph of the identity sends x to x ++ x.
copy : ∀ n → Circuit n (n + n)
copy n = graph (E.source n)

merge : ∀ n → Circuit (n + n) n
merge n = dagger (copy n)

private
  rows-id : (x : Bits n) → G.values n (E.source n) x ≡ x
  rows-id {n} x = E.inputs-id n x x (λ i → i) (λ i → refl)

copy-ok : (x : Bits n) → eval (copy n) x ≡ just (x ++ x)
copy-ok {n} x = trans (graph-ok (E.source n) x) (cong (λ y → just (x ++ y)) (rows-id x))

-- A semantic comparison with the earlier internal routed diagram.
copy-agrees : (x : Bits n) → eval (copy n) x ≡ Check.I.eval [] (R.W.Δ 0 n) x
copy-agrees {n} x = trans (copy-ok x) (sym (dup-eval n x))

merge-ok : (x : Bits n) → eval (merge n) (x ++ x) ≡ just x
merge-ok {n} x = reverse-ok (copy n) x _ (copy-ok x)

merge-only : (x y z : Bits n) → eval (merge n) (x ++ y) ≡ just z →
             (x ≡ z) × (y ≡ x)
merge-only {n} x y z ok with only-on-graph (E.source n) x y z ok
... | a , b = a , trans b (rows-id x)

copy-merge : ∀ n → lift 0 (copy n ▷ merge n) ≋ lift 0 (id {n})
copy-merge n = left-inverse (E.source n)
