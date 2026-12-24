------------------------------------------------------------------------
-- Presentations of groups
--
-- Lifting Coxeter derivations. In a fibre of π any two words differ
-- by at most one z. The Clifford action will distinguish the two.
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

module Examples.Groups.Double-Cover-Symmetric.Lifting where

open import Data.Nat.Base using (ℕ)
open import Data.Sum.Base using (_⊎_ ; inj₁ ; inj₂)
open import Examples.Groups.Double-Cover-Symmetric.Projection
  using (erase ; lift ; π ; _≈ₚ_)
open import Examples.Groups.Double-Cover-Symmetric.Syntactics
open import Examples.Groups.Symmetric.Completeness using (completeness)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_)
open import Word.Base using ([_]ʷ ; ε ; _•_)

import Examples.Groups.Symmetric.Syntactics as S
import Presentation.Base as PB

private
  variable
    n : ℕ

------------------------------------------------------------------------
-- Congruence up to the central involution

module _ {n : ℕ} where
  open Theory n

  private
    variable
      u v w u′ v′ : Circuit n

  infix 4 _≈±_
  _≈±_ : Circuit n → Circuit n → Set
  u ≈± v = u ≈ v ⊎ u ≈ z • v

  sym± : u ≈± v → v ≈± u
  sym± (inj₁ p) = inj₁ (sym p)
  sym± (inj₂ p) = inj₂ (sym (trans (cright p) (z-cancel _)))

  trans± : u ≈± v → v ≈± w → u ≈± w
  trans± (inj₁ p) (inj₁ q) = inj₁ (trans p q)
  trans± (inj₁ p) (inj₂ q) = inj₂ (trans p q)
  trans± (inj₂ p) (inj₁ q) = inj₂ (trans p (cright q))
  trans± (inj₂ p) (inj₂ q) =
    inj₁ (trans p (trans (cright q) (z-cancel _)))

  cong± : u ≈± u′ → v ≈± v′ → u • v ≈± u′ • v′
  cong± {u′ = u′} p q = trans± (left p) (right q)
    where
    left : ∀ {a b c} → a ≈± b → a • c ≈± b • c
    left (inj₁ e) = inj₁ (cleft e)
    left (inj₂ e) = inj₂ (trans (cleft e) assoc)

    right : ∀ {a b} → a ≈± b → u′ • a ≈± u′ • b
    right (inj₁ e) = inj₁ (cright e)
    right (inj₂ e) = inj₂ (trans (cright e) (trans (sym assoc)
                          (trans (cleft sym (z-comm u′)) assoc)))

private
  shift± : ∀ {w v : Circuit n} → w ≈± v → (w ↑) ≈± (v ↑)
  shift± (inj₁ p) = inj₁ (lemma-cong↑ _ _ p)
  shift± (inj₂ p) = inj₂ (PB.trans (lemma-cong↑ _ _ p)
                                   (PB.cong (PB.axiom z↑=z) PB.refl))

------------------------------------------------------------------------
-- Lifting commutes with the wire shift.

private
  lift-↑ : (w : S.Circuit n) → lift (w S.↑) ≡ (lift w ↑)
  lift-↑ [ g ]ʷ  = Eq.refl
  lift-↑ ε       = Eq.refl
  lift-↑ (u • v) = Eq.cong₂ _•_ (lift-↑ u) (lift-↑ v)

  lift-eraseᵍ : (g : Gen n) → [ g ]ʷ ≈± lift (erase [ g ]ʷ)
  lift-eraseᵍ z-gen = inj₂ (PB.sym PB.right-unit)
  lift-eraseᵍ t-gen = inj₁ PB.refl
  lift-eraseᵍ (g ↥) rewrite lift-↑ (erase [ g ]ʷ) =
    shift± (lift-eraseᵍ g)

  lift-erase : (w : Circuit n) → w ≈± lift (erase w)
  lift-erase [ g ]ʷ  = lift-eraseᵍ g
  lift-erase ε       = inj₁ PB.refl
  lift-erase (u • v) = cong± (lift-erase u) (lift-erase v)

  lift-ax : ∀ {u v} → n S.VRel, u === v → lift u ≈± lift v
  lift-ax (S.srel S.order)       = inj₁ (PB.axiom (srel order))
  lift-ax (S.srel S.yang-baxter) = inj₁ (PB.axiom (srel yang-baxter))
  lift-ax (S.comm₂ S.σ-gate g)   = inj₂ (PB.axiom (comm₂ g))
  lift-ax (S.cong↑ {_} {u} {v} p) rewrite lift-↑ u | lift-↑ v =
    shift± (lift-ax p)

  lift-cong : ∀ {u v} → PB._≈_ (n S.VRel,_===_) u v →
              lift u ≈± lift v
  lift-cong PB.refl        = inj₁ PB.refl
  lift-cong (PB.sym p)     = sym± (lift-cong p)
  lift-cong (PB.trans p q) = trans± (lift-cong p) (lift-cong q)
  lift-cong (PB.cong p q)  = cong± (lift-cong p) (lift-cong q)
  lift-cong PB.assoc       = inj₁ PB.assoc
  lift-cong PB.left-unit   = inj₁ PB.left-unit
  lift-cong PB.right-unit  = inj₁ PB.right-unit
  lift-cong (PB.axiom a)   = lift-ax a

same-fibre : ∀ {w v : Circuit n} → π w ≈ₚ π v → w ≈± v
same-fibre {w = w} {v} p = trans± (lift-erase w)
  (trans± (lift-cong (completeness {x = erase w} {y = erase v} p))
          (sym± (lift-erase v)))
