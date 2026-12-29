{-# OPTIONS --cubical-compatible --safe #-}

-- A one-wire language with a gate P(a) for every phase label a.
-- Equality of labels is supplied by the monoid (e.g. modulo a period).
-- This is an algebraic phase model, with no analytic or matrix assumptions.
module Circuit.Parameterised.PhaseWords where

open import Algebra.Bundles using (Monoid ; CommutativeRing)
open import Data.Bool.Base using (Bool ; false ; true)
open import Data.Bool.Properties using (xor-∧-commutativeRing)
open import Level using (0ℓ)
open import Word.Base using (Word ; WRel ; [_]ʷ ; ε ; _•_)
import Presentation.Base as Presentation

module Phases (M : Monoid 0ℓ 0ℓ) where
  module A = Monoid M
  open A public using (Carrier) renaming (ε to zero ; _≈_ to _≈ₚ_ ; _∙_ to _+_)

  P : Carrier → Word Carrier
  P a = [ a ]ʷ

  data Rule : WRel Carrier where
    zero-phase : Rule (P zero) ε
    fusion : ∀ a b → Rule (P a • P b) (P (a + b))
    rename : ∀ {a b} → a ≈ₚ b → Rule (P a) (P b)

  open Presentation Rule public using (_≈_ ; axiom ; refl ; sym ; trans ; cong)

  private variable
    u v : Word Carrier

  sum : Word Carrier → Carrier
  sum ε       = zero
  sum [ a ]ʷ  = a
  sum (u • v) = sum u + sum v

  -- Preserve the basis bit and update its phase accumulator.
  run : Word Carrier → Bool → Carrier → Carrier
  run w false a = a
  run w true  a = a + sum w

  run-seq : ∀ u v b a → run (u • v) b a ≈ₚ run v b (run u b a)
  run-seq u v false a = A.refl
  run-seq u v true  a = A.sym (A.assoc a (sum u) (sum v))

  preserves : u ≈ v → sum u ≈ₚ sum v
  preserves (axiom zero-phase)   = A.refl
  preserves (axiom (fusion a b)) = A.refl
  preserves (axiom (rename p))   = p
  preserves refl                 = A.refl
  preserves (sym p)              = A.sym (preserves p)
  preserves (trans p q)          = A.trans (preserves p) (preserves q)
  preserves (cong p q)           = A.∙-cong (preserves p) (preserves q)
  preserves (Presentation.assoc {w = w} {v = v} {u = u}) =
    A.assoc (sum w) (sum v) (sum u)
  preserves (Presentation.left-unit {w = w}) = A.identityˡ (sum w)
  preserves (Presentation.right-unit {w = w}) = A.identityʳ (sum w)

  sound : u ≈ v → ∀ b a → run u b a ≈ₚ run v b a
  sound p false a = A.refl
  sound p true  a = A.∙-cong A.refl (preserves p)

  normalize : ∀ w → w ≈ P (sum w)
  normalize ε       = sym (axiom zero-phase)
  normalize [ a ]ʷ  = refl
  normalize (u • v) = trans (cong (normalize u) (normalize v))
                            (axiom (fusion (sum u) (sum v)))

  -- The single probe (true, zero) suffices to recover the total phase.
  complete : (∀ b a → run u b a ≈ₚ run v b a) → u ≈ v
  complete {u} {v} equal =
    trans (normalize u) (trans (axiom (rename same)) (sym (normalize v)))
    where
      same : sum u ≈ₚ sum v
      same = A.trans (A.sym (A.identityˡ (sum u)))
                     (A.trans (equal true zero) (A.identityˡ (sum v)))

-- Half-turns add modulo two. The two labels denote 0 and π.
module HalfTurns where
  open Phases (CommutativeRing.+-monoid xor-∧-commutativeRing) public

  Z = P true

  Z² : Z • Z ≈ ε
  Z² = trans (axiom (fusion true true)) (axiom zero-phase)
