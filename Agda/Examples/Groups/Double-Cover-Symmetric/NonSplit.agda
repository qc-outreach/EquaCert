------------------------------------------------------------------------
-- Presentations of groups
--
-- No homomorphic section of π exists when n ≥ 4. Every lift of
-- (1 2) fails to commute with every lift of (3 4).
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

module Examples.Groups.Double-Cover-Symmetric.NonSplit where

open import Algebra.Bundles using (Group)
open import Algebra.Morphism.Structures using (module GroupMorphisms)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Examples.Groups.Double-Cover-Symmetric.Extension
  using (ι ; ι-comm ; difference ; distinct)
open import Examples.Groups.Double-Cover-Symmetric.Projection
  using (π ; π-cong ; _≈ₚ_)
open import Examples.Groups.Double-Cover-Symmetric.Syntactics
open import Examples.Groups.Symmetric.Semantics
  using (Perm ; Permutation′-group)
open import Notations using (₄₊)
open import Relation.Nullary using (¬_)
open import Word.Base using (_•_)

import Examples.Groups.Symmetric.Syntactics as S
import Relation.Binary.Reasoning.Setoid as SR

private module _ {n : ℕ} where
  open Theory n
  open SR (Group.setoid (Cover n))

  -- Multiplying a lift by a central element preserves commutation.
  strip : ∀ {u v w : Circuit n} → π u ≈ₚ π v →
          u • w ≈ w • u → v • w ≈ w • v
  strip {u} {v} {w} p q with difference {w = u} {v} p
  ... | b , r = •-cancelˡ {g = ι b} (begin
      ι b • v • w   ≈⟨ assoc ⟨
      (ι b • v) • w ≈⟨ cleft r ⟨
      u • w         ≈⟨ q ⟩
      w • u         ≈⟨ cright r ⟩
      w • ι b • v   ≈⟨ assoc ⟨
      (w • ι b) • v ≈⟨ cleft ι-comm b w ⟨
      (ι b • w) • v ≈⟨ assoc ⟩
      ι b • w • v   ∎)


module _ {n : ℕ} where
  private
    module P = Group (Permutation′-group (₄₊ n))
    module H = GroupMorphisms P.rawGroup (Group.rawGroup (Cover (₄₊ n)))
    a b : Circuit (₄₊ n)
    a = t
    b = t ↑ ↑

    x y : Perm (₄₊ n)
    x = π a
    y = π b

  open Theory (₄₊ n)
  open SR (Group.setoid (Cover (₄₊ n)))

  lifts-do-not-commute : ∀ {u v} →
    π u ≈ₚ x → π v ≈ₚ y → ¬ (u • v ≈ v • u)
  lifts-do-not-commute {u} {v} p q e =
    distinct (a • b) (trans (sym (axiom (comm₂ S.σ-gen)))
      (strip {u = v} {b} q (sym (strip {u = u} {a} p e))))

  nonsplit : (s : Perm (₄₊ n) → Circuit (₄₊ n)) →
    H.IsGroupHomomorphism s → ¬ (∀ ρ → π (s ρ) ≈ₚ ρ)
  nonsplit s hom right =
    lifts-do-not-commute {s x} {s y} (right x) (right y) (begin
      s x • s y   ≈⟨ homo x y ⟨
      s (x P.∙ y) ≈⟨ ⟦⟧-cong {y P.∙ x} {x P.∙ y} comm ⟨
      s (y P.∙ x) ≈⟨ homo y x ⟩
      s y • s x   ∎)
    where
    open H.IsGroupHomomorphism hom using (homo ; ⟦⟧-cong)
    comm : y P.∙ x ≈ₚ x P.∙ y
    comm = π-cong (axiom (comm₂ S.σ-gen))
