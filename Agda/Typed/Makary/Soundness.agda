{-# OPTIONS --cubical-compatible --safe #-}

open import Data.Bool.Base using (Bool)
open import Data.Nat.Base using (ℕ)
module Typed.Makary.Soundness (κ₀ : ℕ) (aff : Bool) where

open import Data.Nat using (ℕ)
open import Data.Product using (_,_ ; proj₁ ; proj₂)
open import Data.Vec using (_∷_)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_)
open import Word.Base using ([_]ʷ ; _•_)

import Presentation.Base as PB

open import Typed.Makary.Semantics κ₀
open import Typed.Makary.Syntactics κ₀ aff
open import Typed.Makary.Interpretation κ₀ aff
open import Data.Bool.Base using (true ; false)
open import Word.Base using (_^_)
open import Typed.Makary.Diagonal.Raw κ₀ aff using (powAt ; wrapN ; validF)
open import Typed.Makary.Count κ₀ aff using (digit)
open import Data.Nat.Base using (_*_)

private
  variable
    n : ℕ

------------------------------------------------------------------------
-- The structural rules

private
  -- The operator of two letters (⟦_⟧ is abstract).
  gen² : (a b : Gen n) → ⟦ [ a ]ʷ • [ b ]ʷ ⟧ ≐ (⟦ a ⟧ᵍ ⊙ ⟦ b ⟧ᵍ)
  gen² a b = ≐-trans (⟦⟧-• [ a ]ʷ [ b ]ʷ) (⊙-cong (⟦⟧-gen a) (⟦⟧-gen b))

  -- Phases add in either order.
  swapᵖ : ∀ {A : Set} (y : A) (a b : Residue) → (y , a + b) ≡ (y , b + a)
  swapᵖ y a b = Eq.cong (y ,_) (+-comm a b)

  -- The scalar and any operator commute.
  ω-comm : (G : Op n) → (G ⊙ ωₒ) ≐ (ωₒ ⊙ G)
  ω-comm G x = swapᵖ _ 𝟙 (proj₂ (G x))

  -- A one-wire gate and an operator shifted past it.
  X-comm : (G : Op n) → (up G ⊙ Xₒ) ≐ (Xₒ ⊙ up G)
  X-comm G (a ∷ x) = swapᵖ _ 𝟘 (proj₂ (G x))

  T-comm : (G : Op n) → (up G ⊙ Tₒ) ≐ (Tₒ ⊙ up G)
  T-comm G (a ∷ x) = swapᵖ _ _ (proj₂ (G x))

  -- A two-wire gate and an operator shifted twice.
  CNOT-comm : (G : Op n) → (up (up G) ⊙ CNOTₒ) ≐ (CNOTₒ ⊙ up (up G))
  CNOT-comm G (t ∷ c ∷ x) = swapᵖ _ 𝟘 (proj₂ (G x))

  SWAP-comm : (G : Op n) → (up (up G) ⊙ SWAPₒ) ≐ (SWAPₒ ⊙ up (up G))
  SWAP-comm G (a ∷ b ∷ x) = swapᵖ _ 𝟘 (proj₂ (G x))

  -- The scalar is the same on every wire.
  up-ω : up (ωₒ {n}) ≐ ωₒ
  up-ω (a ∷ x) = Eq.refl

-- The derivation moves up a wire, and so does its operator.
cong↑-sound : {w v : Circuit n} → ⟦ w ⟧ ≐ ⟦ v ⟧ → ⟦ w ↑ ⟧ ≐ ⟦ v ↑ ⟧
cong↑-sound {w = w} {v} e =
  ≐-trans (up-word w) (≐-trans (up-cong e) (≐-sym (up-word v)))

comm₁-sound : (h : Gate 1) (g : Gen n) →
              ⟦ [ g ↥ ]ʷ • [ gate₁ h ]ʷ ⟧ ≐ ⟦ [ gate₁ h ]ʷ • [ g ↥ ]ʷ ⟧
comm₁-sound (X-gate a) g =
  ≐-trans (gen² (g ↥) (X-gen a)) (≐-trans (X-comm ⟦ g ⟧ᵍ) (≐-sym (gen² (X-gen a) (g ↥))))
comm₁-sound T-gate g =
  ≐-trans (gen² (g ↥) T-gen) (≐-trans (T-comm ⟦ g ⟧ᵍ) (≐-sym (gen² T-gen (g ↥))))

comm₂-sound : (h : Gate 2) (g : Gen n) →
              ⟦ [ g ↥ ↥ ]ʷ • [ gate₂ h ]ʷ ⟧ ≐ ⟦ [ gate₂ h ]ʷ • [ g ↥ ↥ ]ʷ ⟧
comm₂-sound CNOT-gate g =
  ≐-trans (gen² (g ↥ ↥) CNOT-gen)
    (≐-trans (CNOT-comm ⟦ g ⟧ᵍ) (≐-sym (gen² CNOT-gen (g ↥ ↥))))
comm₂-sound SWAP-gate g =
  ≐-trans (gen² (g ↥ ↥) SWAP-gen)
    (≐-trans (SWAP-comm ⟦ g ⟧ᵍ) (≐-sym (gen² SWAP-gen (g ↥ ↥))))

-- Soundness of the axioms

axiom-sound : {w v : Circuit n} → n VRel, w === v → ⟦ w ⟧ ≐ ⟦ v ⟧
axiom-sound (srel (srel F₁)) (b ∷ x) =
  Eq.trans (powAt {a = T} {digit b} (unit b x) M) (Eq.cong ((b ∷ x) ,_) (wrapN (digit b)))
  where
  unit : ∀ {i} b (x : Bits i) → ⟦ T ⟧ (b ∷ x) ≡ (b ∷ x , res (digit b))
  unit true x = Eq.refl
  unit false x = Eq.refl
axiom-sound (srel (srel (Fᵣ s lo hi))) x = validF s hi x
axiom-sound (srel (srel (D₀ a))) x = Eq.trans (powAt {x = x} {a = scalar a} {1} Eq.refl M)
  (Eq.cong (x ,_) (wrapN 1))
axiom-sound (srel (srel B₂)) (b ∷ c ∷ x) =
  Eq.cong ((Data.Bool.Base._xor_ c b ∷ c ∷ x) ,_) (+-comm (Data.Bool.Base.if c then 𝟙 else 𝟘) 𝟘)
axiom-sound (srel (srel (DXR a))) (true ∷ x) =
  Eq.cong ((true ∷ x) ,_) (Eq.trans (+-identityʳ _) (Eq.trans (+-identityʳ _) (+-identityʳ 𝟙)))
axiom-sound (srel (srel (DXR a))) (false ∷ x) =
  Eq.cong ((false ∷ x) ,_) (Eq.trans (+-identityʳ (𝟘 + 𝟙)) (+-identityˡ 𝟙))
axiom-sound (srel (srel B₁)) (true ∷ true ∷ x) = Eq.refl
axiom-sound (srel (srel B₁)) (true ∷ false ∷ x) = Eq.refl
axiom-sound (srel (srel B₁)) (false ∷ true ∷ x) = Eq.refl
axiom-sound (srel (srel B₁)) (false ∷ false ∷ x) = Eq.refl
axiom-sound (srel (srel T₁)) (true ∷ true ∷ true ∷ x) = Eq.refl
axiom-sound (srel (srel T₁)) (true ∷ true ∷ false ∷ x) = Eq.refl
axiom-sound (srel (srel T₁)) (true ∷ false ∷ true ∷ x) = Eq.refl
axiom-sound (srel (srel T₁)) (true ∷ false ∷ false ∷ x) = Eq.refl
axiom-sound (srel (srel T₁)) (false ∷ true ∷ true ∷ x) = Eq.refl
axiom-sound (srel (srel T₁)) (false ∷ true ∷ false ∷ x) = Eq.refl
axiom-sound (srel (srel T₁)) (false ∷ false ∷ true ∷ x) = Eq.refl
axiom-sound (srel (srel T₁)) (false ∷ false ∷ false ∷ x) = Eq.refl
axiom-sound (srel (srel (DX a))) (true ∷ x) = Eq.refl
axiom-sound (srel (srel (DX a))) (false ∷ x) = Eq.refl
axiom-sound (srel (srel (BX a))) (true ∷ true ∷ x) = Eq.refl
axiom-sound (srel (srel (BX a))) (true ∷ false ∷ x) = Eq.refl
axiom-sound (srel (srel (BX a))) (false ∷ true ∷ x) = Eq.refl
axiom-sound (srel (srel (BX a))) (false ∷ false ∷ x) = Eq.refl

axiom-sound (srel (σrel σ-inv)) (a ∷ b ∷ x) = Eq.refl
axiom-sound (srel (σrel (σ-nat₂ SWAP-gate))) (a ∷ b ∷ c ∷ x) = Eq.refl
axiom-sound (srel (σrel (σ-nat₁ (X-gate v)))) (a ∷ b ∷ x) = Eq.refl
axiom-sound (srel (σrel (σ-nat₁ T-gate))) (a ∷ b ∷ x) = Eq.cong ((b ∷ a ∷ x) ,_) (+-comm 𝟘 (Data.Bool.Base.if b then 𝟙 else 𝟘))
axiom-sound (srel (σrel (σ-nat₂ CNOT-gate))) (a ∷ b ∷ c ∷ x) = Eq.refl
axiom-sound (srel (σrel (σ-nat₃ ())))
-- The structural rules.
axiom-sound (cong↑ {w = w} {v} r) = cong↑-sound {w = w} {v} (axiom-sound r)
axiom-sound (comm₁ h g)        = comm₁-sound h g
axiom-sound (comm₂ h g)        = comm₂-sound h g
axiom-sound (comm₃ () g)
axiom-sound (ω↑=ω (ω-gate v)) (a ∷ x) = Eq.refl

------------------------------------------------------------------------
-- Soundness of the congruence (Proposition 3.7)
--
-- Closing under the monoid congruence is the library's job
-- (StarInterp.Extend.Cong), for the reading built from the monoid,
-- which is ⟦_⟧ (Interpretation.⟦⟧ᴱ-def).

axiom-soundᴱ : {w v : Circuit n} → n VRel, w === v →
               Ext.⟦_⟧ᴱ n w ≐ Ext.⟦_⟧ᴱ n v
axiom-soundᴱ {w = w} {v} r = ⟦⟧ᴱ-≐ {w = w} {v} (axiom-sound r)

soundᴱ : {w v : Circuit n} → n ⊢ w ≈ v → Ext.⟦_⟧ᴱ n w ≐ Ext.⟦_⟧ᴱ n v
soundᴱ {n} = Ext.Cong.fʷ-cong n axiom-soundᴱ

sound : {w v : Circuit n} → n ⊢ w ≈ v → ⟦ w ⟧ ≐ ⟦ v ⟧
sound {w = w} {v} e = ≐-⟦⟧ᴱ {w = w} {v} (soundᴱ e)
