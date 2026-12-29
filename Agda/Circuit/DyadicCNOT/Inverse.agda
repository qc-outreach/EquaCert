{-# OPTIONS --safe --cubical-compatible #-}
open import Data.Bool.Base using (Bool ; true ; false)
open import Data.Nat.Base using (ℕ)
module Circuit.DyadicCNOT.Inverse (κ₀ : ℕ) (aff : Bool) where

open import Notations
open import Presentation.GroupLike using (module Group-Lemmas)
open import Circuit.DyadicCNOT.Syntactics κ₀ aff
open import Circuit.DyadicCNOT.Units κ₀ aff
private variable n : ℕ

module Inv (n : ℕ) = Group-Lemmas (n VRel,_===_) (grouplike {n})

infix 8 _⁻¹
_⁻¹ : Circuit n → Circuit n
_⁻¹ {n} = Inv._⁻¹ n

------------------------------------------------------------------------
