{-# OPTIONS --safe --cubical-compatible #-}
open import Data.Bool.Base using (Bool ; true ; false)
open import Data.Nat.Base using (ℕ)
module Typed.Makary.Inverse (κ₀ : ℕ) (aff : Bool) where

open import Notations
open import Presentation.GroupLike using (module Group-Lemmas)
open import Typed.Makary.Syntactics κ₀ aff
open import Typed.Makary.Units κ₀ aff
private variable n : ℕ

module Inv (n : ℕ) = Group-Lemmas (n VRel,_===_) (grouplike {n})

infix 8 _⁻¹
_⁻¹ : Circuit n → Circuit n
_⁻¹ {n} = Inv._⁻¹ n

------------------------------------------------------------------------
