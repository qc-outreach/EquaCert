------------------------------------------------------------------------
-- Presentations of groups
--
-- Evaluating circuits on basis states
--
-- A circuit's operator sends x to (fn w x , ph w x): the basis state
-- it lands on and the phase picked up on the way.  The interpretation
-- is abstract (Interpretation); here are the equations that let one
-- compute fn and ph on products, shifts and gates, together with the
-- two facts about operators of circuits that come from their being
-- invertible: a circuit can be cancelled on the right of an equation
-- of operators, and fn w is injective.  Both come from soundness and
-- the syntactic inverse of Presentation.GroupLike.
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

open import Data.Bool.Base using (Bool)
open import Data.Nat.Base using (ℕ)
module Typed.Makary.Basic (κ₀ : ℕ) (aff : Bool) where

open import Data.Bool using (Bool ; true ; false ; not ; _xor_ ; if_then_else_)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_ ; proj₁ ; proj₂)
open import Data.Vec using (_∷_)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_)
open import Word.Base using ([_]ʷ ; ε ; _•_)

open import Notations using (₁₊ ; ₂₊)
open import Presentation.GroupLike using (module Group-Lemmas)

open import Typed.Makary.Semantics κ₀
open import Typed.Makary.Syntactics κ₀ aff
open import Typed.Makary.Interpretation κ₀ aff
open import Typed.Makary.Reasoning κ₀ aff using ()
open import Typed.Makary.Reasoning κ₀ aff using (module Width)

private
  variable
    n : ℕ
    a b : Bool
    x y : Bits n
    w v : Circuit n

------------------------------------------------------------------------
open import Typed.Makary.Inverse κ₀ aff public
-- The state and the phase

fn : Circuit n → Bits n → Bits n
fn w x = proj₁ (⟦ w ⟧ x)

ph : Circuit n → Bits n → Residue
ph w x = proj₂ (⟦ w ⟧ x)

fn-• : (w v : Circuit n) (x : Bits n) → fn (w • v) x ≡ fn w (fn v x)
fn-• w v x = Eq.cong proj₁ (⟦⟧-• w v x)

ph-• : (w v : Circuit n) (x : Bits n) → ph (w • v) x ≡ ph v x + ph w (fn v x)
ph-• w v x = Eq.cong proj₂ (⟦⟧-• w v x)

fn-ε : (x : Bits n) → fn ε x ≡ x
fn-ε x = Eq.cong proj₁ (⟦⟧-ε x)

ph-ε : (x : Bits n) → ph ε x ≡ 𝟘
ph-ε x = Eq.cong proj₂ (⟦⟧-ε x)

fn-↑ : (w : Circuit n) (a : Bool) (x : Bits n) → fn (w ↑) (a ∷ x) ≡ a ∷ fn w x
fn-↑ w a x = Eq.cong proj₁ (up-word w (a ∷ x))

ph-↑ : (w : Circuit n) (a : Bool) (x : Bits n) → ph (w ↑) (a ∷ x) ≡ ph w x
ph-↑ w a x = Eq.cong proj₂ (up-word w (a ∷ x))

-- The gates.
fn-T : (a : Bool) (x : Bits n) → fn T (a ∷ x) ≡ a ∷ x
fn-T a x = Eq.cong proj₁ (⟦⟧-gen T-gen (a ∷ x))

ph-T : (a : Bool) (x : Bits n) → ph T (a ∷ x) ≡ (if a then 𝟙 else 𝟘)
ph-T a x = Eq.cong proj₂ (⟦⟧-gen T-gen (a ∷ x))

fn-CNOT : (t c : Bool) (x : Bits n) → fn CNOT (t ∷ c ∷ x) ≡ (c xor t) ∷ c ∷ x
fn-CNOT t c x = Eq.cong proj₁ (⟦⟧-gen CNOT-gen (t ∷ c ∷ x))

ph-CNOT : (t c : Bool) (x : Bits n) → ph CNOT (t ∷ c ∷ x) ≡ 𝟘
ph-CNOT t c x = Eq.cong proj₂ (⟦⟧-gen CNOT-gen (t ∷ c ∷ x))

fn-SWAP : (a b : Bool) (x : Bits n) → fn SWAP (a ∷ b ∷ x) ≡ b ∷ a ∷ x
fn-SWAP a b x = Eq.cong proj₁ (⟦⟧-gen SWAP-gen (a ∷ b ∷ x))

ph-SWAP : (a b : Bool) (x : Bits n) → ph SWAP (a ∷ b ∷ x) ≡ 𝟘
ph-SWAP a b x = Eq.cong proj₂ (⟦⟧-gen SWAP-gen (a ∷ b ∷ x))

------------------------------------------------------------------------
