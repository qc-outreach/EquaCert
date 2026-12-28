{-# OPTIONS --safe --cubical-compatible #-}

-- Exercise both outcomes on two qubits. Here R₃ is a T gate.
module Circuit.Pilots.DyadicTests where

open import Circuit.Pilots.Dyadic 2 3
open import Word.Base using ([_]ʷ ; _•_ ; ε ; _^_)
open import Data.Fin.Base using (zero ; suc)
open import Relation.Nullary.Decidable.Core using (does)
open import Data.Bool.Base using (true ; false)
import Relation.Binary.PropositionalEquality as E

C T₁ T₂ : W
C = [ cx zero (suc zero) (λ ()) ]ʷ
T₁ = [ rot zero ]ʷ
T₂ = [ rot (suc zero) ]ʷ

control-commutes : does (decide (C • T₁) (T₁ • C)) E.≡ true
control-commutes = E.refl

target-does-not : does (decide (C • T₂) (T₂ • C)) E.≡ false
target-does-not = E.refl

period : does (decide (T₁ ^ 8) ε) E.≡ true
period = E.refl

half-period : does (decide (T₁ ^ 4) ε) E.≡ false
half-period = E.refl
