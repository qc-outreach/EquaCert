------------------------------------------------------------------------
-- Build your own equational theory
--
-- Worked extension. Add Z = diag(1,−1) as a primitive gate.
-- With S⁴ ≈ ε and Z ≈ S • S we can derive every valid equality
-- between words in S and Z. Run ./check solution to check this file.
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

module Templates.Solution where

import Relation.Binary.PropositionalEquality as Eq
open import Word.Base using (Word ; WRel ; [_]ʷ ; ε ; _•_)

------------------------------------------------------------------------
-- 1. Syntax. A gate becomes a one-letter word via [_]ʷ.

data Gate : Set where
  s-gate : Gate
  z-gate : Gate

S : Word Gate
S = [ s-gate ]ʷ

Z : Word Gate
Z = [ z-gate ]ʷ

data Rule : WRel Gate where
  cycle : Rule (((S • S) • S) • S) ε
  expand-Z : Rule Z (S • S)

-- Rule lists axioms. The relation ≈ includes everything they derive.
open import Presentation.Base Rule

------------------------------------------------------------------------
-- 2. Semantics. Each circuit fixes |0⟩ and multiplies |1⟩ by a phase.

data Phase : Set where
  one i minus-one minus-i : Phase

turn : Phase → Phase
turn one       = i
turn i         = minus-one
turn minus-one = minus-i
turn minus-i   = one

-- Multiplication by −1, specified independently of S.
half : Phase → Phase
half one       = minus-one
half i         = minus-i
half minus-one = one
half minus-i   = i

-- Run u first in u • v. Start at one to read the lower diagonal entry.
⟦_⟧ : Word Gate → Phase → Phase
⟦ [ s-gate ]ʷ ⟧ p = turn p
⟦ [ z-gate ]ʷ ⟧ p = half p
⟦ ε ⟧           p = p
⟦ u • v ⟧       p = ⟦ v ⟧ (⟦ u ⟧ p)

infix 4 _≃_
_≃_ : Word Gate → Word Gate → Set
u ≃ v = ⟦ u ⟧ one Eq.≡ ⟦ v ⟧ one

------------------------------------------------------------------------
-- 3. Soundness. Check each axiom at every possible incoming phase.
-- The other cases handle the general laws of derivations.

half-is-two-turns : ∀ p → half p Eq.≡ turn (turn p)
half-is-two-turns one       = Eq.refl
half-is-two-turns i         = Eq.refl
half-is-two-turns minus-one = Eq.refl
half-is-two-turns minus-i   = Eq.refl

sound-at : ∀ {u v} → u ≈ v → ∀ p → ⟦ u ⟧ p Eq.≡ ⟦ v ⟧ p
sound-at (axiom cycle) one       = Eq.refl
sound-at (axiom cycle) i         = Eq.refl
sound-at (axiom cycle) minus-one = Eq.refl
sound-at (axiom cycle) minus-i   = Eq.refl
sound-at (axiom expand-Z) p      = half-is-two-turns p
sound-at refl          p = Eq.refl
sound-at (sym d)       p = Eq.sym (sound-at d p)
sound-at (trans d e)   p = Eq.trans (sound-at d p) (sound-at e p)
sound-at (cong {w' = u′} {v = v} d e) p =
  Eq.trans (Eq.cong ⟦ v ⟧ (sound-at d p)) (sound-at e (⟦ u′ ⟧ p))
sound-at assoc         p = Eq.refl
sound-at left-unit     p = Eq.refl
sound-at right-unit    p = Eq.refl

sound : ∀ {u v} → u ≈ v → u ≃ v
sound d = sound-at d one

------------------------------------------------------------------------
-- 4. Normalization. Choose one word for each phase.

canon : Phase → Word Gate
canon one       = ε
canon i         = S
canon minus-one = S • S
canon minus-i   = (S • S) • S

step-S : ∀ p → canon p • S ≈ canon (turn p)
step-S one       = left-unit
step-S i         = refl
step-S minus-one = refl
step-S minus-i   = axiom cycle

-- Replace Z by S • S under the prefix, then absorb each S in turn.
step-Z : ∀ p → canon p • Z ≈ canon (half p)
step-Z p rewrite half-is-two-turns p =
  trans (cong refl (axiom expand-Z))
        (trans (sym assoc)
               (trans (cong (step-S p) refl) (step-S (turn p))))

-- The prefix already has the form canon p. Read the remaining word.
reduce : ∀ p w → canon p • w ≈ canon (⟦ w ⟧ p)
reduce p [ s-gate ]ʷ = step-S p
reduce p [ z-gate ]ʷ = step-Z p
reduce p ε           = right-unit
reduce p (u • v)     =
  trans (sym assoc) (trans (cong (reduce p u) refl) (reduce (⟦ u ⟧ p) v))

normalize : ∀ w → w ≈ canon (⟦ w ⟧ one)
normalize w = trans (sym left-unit) (reduce one w)

------------------------------------------------------------------------
-- 5. Completeness. Join two reductions at their common normal form.

complete : ∀ {u v} → u ≃ v → u ≈ v
complete {u} {v} equal =
  trans (normalize u)
        (trans (refl' (Eq.cong canon equal)) (sym (normalize v)))

-- Agda computes the two phases. Completeness supplies the derivation.
two-halves : (S • S) • (S • S) ≈ ε
two-halves = complete Eq.refl

cancel-Z : Z • Z ≈ ε
cancel-Z = complete Eq.refl

commute : Z • S ≈ S • Z
commute = complete Eq.refl
