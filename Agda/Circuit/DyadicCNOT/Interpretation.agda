{-# OPTIONS --cubical-compatible --safe #-}

open import Data.Bool.Base using (Bool)
open import Data.Nat.Base using (ℕ)
module Circuit.DyadicCNOT.Interpretation (κ₀ : ℕ) (aff : Bool) where

open import Data.Nat using (ℕ) renaming (_+_ to _+ℕ_)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_)
open import Word.Base using (Word ; [_]ʷ ; ε ; _•_)

open import Notations using (₁₊ ; ₂₊)

open import Circuit.DyadicCNOT.Semantics κ₀
open import Circuit.DyadicCNOT.Syntactics κ₀ aff

private
  variable
    k n : ℕ

------------------------------------------------------------------------
-- Denotation of generators and words

⟦_⟧ᵍ : Gen n → Op n
⟦ ω-gen a ⟧ᵍ = ωₒ
⟦ X-gen a ⟧ᵍ = Xₒ
⟦ T-gen    ⟧ᵍ = Tₒ
⟦ CNOT-gen ⟧ᵍ = CNOTₒ
⟦ SWAP-gen ⟧ᵍ = SWAPₒ
⟦ g ↥      ⟧ᵍ = up ⟦ g ⟧ᵍ

⟦_⟧ : Circuit n → Op n
⟦ [ g ]ʷ ⟧ = ⟦ g ⟧ᵍ
⟦ ε ⟧      = Idₒ
⟦ w • v ⟧  = ⟦ w ⟧ ⊙ ⟦ v ⟧

abstract
  ⟦⟧-gen : (g : Gen n) → ⟦ [ g ]ʷ ⟧ ≐ ⟦ g ⟧ᵍ
  ⟦⟧-gen g = ≐-refl ⟦ g ⟧ᵍ

  ⟦⟧-ε : ⟦_⟧ {n} ε ≐ Idₒ
  ⟦⟧-ε = ≐-refl Idₒ

  ⟦⟧-• : (w v : Circuit n) → ⟦ w • v ⟧ ≐ (⟦ w ⟧ ⊙ ⟦ v ⟧)
  ⟦⟧-• w v = ≐-refl (⟦ w ⟧ ⊙ ⟦ v ⟧)

  ⟦⟧-•₃ : (a b c : Circuit n) → ⟦ a • (b • c) ⟧ ≐ (⟦ a ⟧ ⊙ (⟦ b ⟧ ⊙ ⟦ c ⟧))
  ⟦⟧-•₃ a b c = ≐-refl (⟦ a ⟧ ⊙ (⟦ b ⟧ ⊙ ⟦ c ⟧))

-- The same reading as StarInterp builds it from the monoid, for the
-- presentation machinery; the two agree on the nose.
module Ext (n : ℕ) where
  open import Normalization.StarInterp (n VRel,_===_)
  open Extend (Op-monoid n) ⟦_⟧ᵍ public
    renaming (⟦_⟧ to ⟦_⟧ᴱ)

abstract
  ⟦⟧ᴱ-def : (w : Circuit n) → Ext.⟦_⟧ᴱ n w ≡ ⟦ w ⟧
  ⟦⟧ᴱ-def [ g ]ʷ  = Eq.refl
  ⟦⟧ᴱ-def ε       = Eq.refl
  ⟦⟧ᴱ-def (w • v) = Eq.cong₂ _⊙_ (⟦⟧ᴱ-def w) (⟦⟧ᴱ-def v)

⟦⟧ᴱ-≐ : {w v : Circuit n} → ⟦ w ⟧ ≐ ⟦ v ⟧ → Ext.⟦_⟧ᴱ n w ≐ Ext.⟦_⟧ᴱ n v
⟦⟧ᴱ-≐ {w = w} {v} = Eq.subst₂ _≐_ (Eq.sym (⟦⟧ᴱ-def w)) (Eq.sym (⟦⟧ᴱ-def v))

≐-⟦⟧ᴱ : {w v : Circuit n} → Ext.⟦_⟧ᴱ n w ≐ Ext.⟦_⟧ᴱ n v → ⟦ w ⟧ ≐ ⟦ v ⟧
≐-⟦⟧ᴱ {w = w} {v} = Eq.subst₂ _≐_ (⟦⟧ᴱ-def w) (⟦⟧ᴱ-def v)

------------------------------------------------------------------------

abstract
  up-word : (w : Circuit n) → ⟦ w ↑ ⟧ ≐ up ⟦ w ⟧
  up-word [ g ]ʷ  = ≐-refl (up ⟦ g ⟧ᵍ)
  up-word ε       = ≐-sym up-Id
  up-word (w • v) =
    ≐-trans (⊙-cong (up-word w) (up-word v)) (≐-sym (up-⊙ ⟦ w ⟧ ⟦ v ⟧))
