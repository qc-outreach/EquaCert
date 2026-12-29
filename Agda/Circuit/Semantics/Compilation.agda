{-# OPTIONS --safe --cubical-compatible #-}

-- Derivation transfer and preservation of meaning are separate obligations.
-- For languages sharing a model, check the compiler on each primitive once.
open import Circuit.Semantics.Model using (Model ; module Interpret)
open import Circuit.Parameterised.Substitution using (Signature ; Sub ; apply)

module Circuit.Semantics.Compilation (M : Model) {G H : Signature}
  (source : ∀ {m n} → G m n → Model.Hom M m n)
  (target : ∀ {m n} → H m n → Model.Hom M m n)
  (expand : Sub G H) where

open Model M
import Circuit.Typed.Diagram as D
module S = Interpret M G source
module T = Interpret M H target

Correct : Set
Correct = ∀ {m n} (g : G m n) → source g ≈ T.eval (expand g)

agree : Correct → ∀ {m n} (f : D.Circuit G m n) → S.eval f ≈ T.eval (apply expand f)
agree ok D.id = refl
agree ok (D.box g) = ok g
agree ok (f D.▷ g) = seq (agree ok f) (agree ok g)
agree ok (f D.⊗ g) = par (agree ok f) (agree ok g)
