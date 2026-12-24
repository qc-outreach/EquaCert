------------------------------------------------------------------------
-- A complete rule set for a single bit
--
-- Imagine a circuit built entirely from NOT gates. Two such circuits
-- give the same output on every input exactly when we can rewrite one
-- into the other using X • X ≈ ε and the laws of composition.
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

module Examples.BitFlip where

open import Data.Bool.Base using (Bool ; false ; true ; not)
import Relation.Binary.PropositionalEquality as Eq
open import Word.Base using (Word ; WRel ; [_]ʷ ; ε ; _•_)

------------------------------------------------------------------------
-- 1. Choose the gates and rules.

data Gate : Set where
  flip : Gate

X : Word Gate
X = [ flip ]ʷ

data Rule : WRel Gate where
  cancel : Rule (X • X) ε

-- The library generates the derivability relation _≈_ from Rule.
open import Presentation.Base Rule

------------------------------------------------------------------------
-- 2. Give circuits a meaning. Run the left circuit first.

⟦_⟧ : Word Gate → Bool → Bool
⟦ [ flip ]ʷ ⟧ b = not b
⟦ ε ⟧         b = b
⟦ u • v ⟧     b = ⟦ v ⟧ (⟦ u ⟧ b)

-- 3. Soundness. Every derivation preserves the output on each input.
-- Only the axiom needs a check specific to the gate set.
sound : ∀ {u v} → u ≈ v → ∀ b → ⟦ u ⟧ b Eq.≡ ⟦ v ⟧ b
sound (axiom cancel) false = Eq.refl
sound (axiom cancel) true  = Eq.refl
sound refl           b = Eq.refl
sound (sym p)        b = Eq.sym (sound p b)
sound (trans p q)    b = Eq.trans (sound p b) (sound q b)
sound (cong {w' = u′} {v = v} p q) b =
  Eq.trans (Eq.cong ⟦ v ⟧ (sound p b)) (sound q (⟦ u′ ⟧ b))
sound assoc          b = Eq.refl
sound left-unit      b = Eq.refl
sound right-unit     b = Eq.refl

------------------------------------------------------------------------
-- 4. Every circuit reduces to ε or X. Its output on false tells us
-- which of these two normal forms to choose.

canon : Bool → Word Gate
canon false = ε
canon true  = X

-- Carry the normal form of the prefix while reading the rest.
-- For u • v, first reduce the prefix followed by u, then process v.
reduce : ∀ b w → canon b • w ≈ canon (⟦ w ⟧ b)
reduce false [ flip ]ʷ = left-unit
reduce true  [ flip ]ʷ = axiom cancel
reduce b     ε         = right-unit
reduce b     (u • v)   =
  trans (sym assoc) (trans (cong (reduce b u) refl) (reduce (⟦ u ⟧ b) v))

normalize : ∀ w → w ≈ canon (⟦ w ⟧ false)
normalize w = trans (sym left-unit) (reduce false w)

-- 5. Completeness. Equal functions agree on false, so both circuits
-- reduce to the same word. Reverse the second reduction to finish.
complete : ∀ {u v} → (∀ b → ⟦ u ⟧ b Eq.≡ ⟦ v ⟧ b) → u ≈ v
complete {u} {v} equal =
  trans (normalize u)
        (trans (refl' (Eq.cong canon (equal false))) (sym (normalize v)))

-- Use completeness to turn a two-row truth table into a derivation.
three-X : (X • X) • X ≈ X
three-X = complete λ where
  false → Eq.refl
  true  → Eq.refl
