-- Semantic cancellation by the derived circuit inverses.
{-# OPTIONS --cubical-compatible --safe #-}

open import Data.Bool.Base using (Bool)
open import Data.Nat.Base using (ℕ)
module Circuit.DyadicCNOT.Evaluation (κ₀ : ℕ) (aff : Bool) where

open import Data.Bool using (Bool ; true ; false ; not ; _xor_ ; if_then_else_)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_ ; proj₁ ; proj₂)
open import Data.Vec using (_∷_)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_)
open import Word.Base using ([_]ʷ ; ε ; _•_)

open import Notations using (₁₊ ; ₂₊)
open import Presentation.GroupLike using (module Group-Lemmas)

open import Circuit.DyadicCNOT.Semantics κ₀
open import Circuit.DyadicCNOT.Syntactics κ₀ aff
open import Circuit.DyadicCNOT.Interpretation κ₀ aff
open import Circuit.DyadicCNOT.Soundness κ₀ aff using (sound)
open import Circuit.DyadicCNOT.Reasoning κ₀ aff using (module Width)

private
  variable
    n : ℕ
    a b : Bool
    x y : Bits n
    w v : Circuit n

------------------------------------------------------------------------
open import Circuit.DyadicCNOT.Basic κ₀ aff public
-- Equal circuits evaluate alike

fn-≈ : n ⊢ w ≈ v → (x : Bits n) → fn w x ≡ fn v x
fn-≈ e x = Eq.cong proj₁ (sound e x)

ph-≈ : n ⊢ w ≈ v → (x : Bits n) → ph w x ≡ ph v x
ph-≈ e x = Eq.cong proj₂ (sound e x)

------------------------------------------------------------------------
-- Circuits are invertible

-- The inverse undoes the state.
fn-⁻¹ : (w : Circuit n) (x : Bits n) → fn (w ⁻¹) (fn w x) ≡ x
fn-⁻¹ {n} w x = Eq.trans (Eq.sym (fn-• (w ⁻¹) w x))
                         (Eq.trans (fn-≈ (Inv.inverseˡ n {g = w}) x) (fn-ε x))

fn-injective : (w : Circuit n) {x y : Bits n} → fn w x ≡ fn w y → x ≡ y
fn-injective w {x} {y} e =
  Eq.trans (Eq.sym (fn-⁻¹ w x)) (Eq.trans (Eq.cong (fn (w ⁻¹)) e) (fn-⁻¹ w y))

-- A circuit cancels on the right of an equation of operators.
cancelʳ-⟦⟧ : (u v c : Circuit n) → ⟦ u • c ⟧ ≐ ⟦ v • c ⟧ → ⟦ u ⟧ ≐ ⟦ v ⟧
cancelʳ-⟦⟧ {n} u v c e =
  ≐-trans (sound (sym (cancel u)))
    (≐-trans (⟦⟧-• (u • c) (c ⁻¹))
      (≐-trans (⊙-cong e (≐-refl ⟦ c ⁻¹ ⟧))
        (≐-trans (≐-sym (⟦⟧-• (v • c) (c ⁻¹))) (sound (cancel v)))))
  where
  open Width n
  cancel : (t : Circuit n) → n ⊢ (t • c) • c ⁻¹ ≈ t
  cancel t = trans assoc (trans (back t (Inv.inverseʳ n)) right-unit)

-- Equal operators one wire up are equal operators.
↑-reflect : (w v : Circuit n) → ⟦ w ↑ ⟧ ≐ ⟦ v ↑ ⟧ → ⟦ w ⟧ ≐ ⟦ v ⟧
↑-reflect w v e x = Eq.cong₂ _,_ fx px
  where
  fx : fn w x ≡ fn v x
  fx = Eq.cong Data.Vec.tail
         (Eq.trans (Eq.sym (fn-↑ w false x))
           (Eq.trans (Eq.cong proj₁ (e (false ∷ x))) (fn-↑ v false x)))
    where import Data.Vec
  px : ph w x ≡ ph v x
  px = Eq.trans (Eq.sym (ph-↑ w false x))
         (Eq.trans (Eq.cong proj₂ (e (false ∷ x))) (ph-↑ v false x))

------------------------------------------------------------------------
-- Completeness at a width

Complete : ℕ → Set
Complete n = ∀ {w v : Circuit n} → ⟦ w ⟧ ≐ ⟦ v ⟧ → n ⊢ w ≈ v

-- A circuit cancels on the left too.
cancelˡ-⟦⟧ : (c u v : Circuit n) → ⟦ c • u ⟧ ≐ ⟦ c • v ⟧ → ⟦ u ⟧ ≐ ⟦ v ⟧
cancelˡ-⟦⟧ {n} c u v e =
  ≐-trans (sound (sym (cancel u)))
    (≐-trans (⟦⟧-• (c ⁻¹) (c • u))
      (≐-trans (⊙-cong (≐-refl ⟦ c ⁻¹ ⟧) e)
        (≐-trans (≐-sym (⟦⟧-• (c ⁻¹) (c • v))) (sound (cancel v)))))
  where
  open Width n
  cancel : (t : Circuit n) → n ⊢ c ⁻¹ • c • t ≈ t
  cancel t = trans (sym assoc) (trans (front t (Inv.inverseˡ n)) left-unit)
