------------------------------------------------------------------------
-- A first Clifford rewrite
--
-- Three consecutive Hadamard gates reduce to one. We prove this
-- directly from the Clifford rules on one wire.
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

module Examples.FirstRewrite where

open import Word.Base using (_•_ ; ε)
open import Examples.Independence.Clifford.Syntactics
  using (Circuit ; H ; H² ; srel ; _⊢_≈_)
import Presentation.Base as PB

-- Read 1 ⊢ u ≈ v as “the rules derive u = v on one wire”.
-- The symbol • composes circuits from left to right and ε is the
-- empty circuit. H² is an axiom in the imported Clifford rule set.
-- The two srel constructors include it first alongside the swap
-- rules and then alongside the other structural rules.
cancel-H : 1 ⊢ H • H ≈ ε
cancel-H = PB.axiom (srel (srel H²))

-- Rewrite the first two gates and keep the rest of the circuit c.
-- PB.cong combines cancel-H with the unchanged c (PB.refl).
-- PB.trans then chains (H • H) • c ≈ ε • c with ε • c ≈ c.
cancel-before : (c : Circuit 1) → 1 ⊢ (H • H) • c ≈ c
cancel-before c = PB.trans (PB.cong cancel-H PB.refl) PB.left-unit

-- The remaining circuit can itself be a single Hadamard gate.
three-H : 1 ⊢ (H • H) • H ≈ H
three-H = cancel-before H
