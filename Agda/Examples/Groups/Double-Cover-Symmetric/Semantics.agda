------------------------------------------------------------------------
-- Presentations of groups
--
-- Coordinates on the cover. The sign of a product includes the
-- correction c x y from multiplying the chosen lifts of x and y.
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

module Examples.Groups.Double-Cover-Symmetric.Semantics where

open import Algebra.Bundles using (Group)
open import Data.Bool.Base using (Bool)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (∃ ; proj₁ ; proj₂)
open import Examples.Groups.Double-Cover-Symmetric.Extension
  using (C₂ ; extension ; ι ; ι-comm ; difference)
open import Examples.Groups.Double-Cover-Symmetric.Projection
  using (π ; section ; section-cong ; section-ε ; π-section)
open import Examples.Groups.Double-Cover-Symmetric.Syntactics
open import Examples.Groups.Symmetric.Semantics
  using (Perm ; Permutation′-group)
open import ForStdlib.Algebra.Construct.FactorSetExtension
  using (IsFactorSet ; IsNormalisedCocycle ; trivialAction
        ; isFactorSet⇒isNormalisedCocycle)
open import Level using (0ℓ)
open import Word.Base using (_•_)

import ForStdlib.Algebra.Construct.CentralExtension as CE
import Relation.Binary.PropositionalEquality as Eq

module _ {n : ℕ} where
  open Theory n
  private module S = Group (Permutation′-group n)

  private
    factor : (x y : Perm n) →
      ∃ λ b → section x • section y ≈ ι b • section (x S.∙ y)
    factor x y = difference {w = section x • section y}
      {section (x S.∙ y)} λ k → Eq.trans
        (S.∙-cong {π (section x)} {x} {π (section y)} {y}
          (π-section x) (π-section y) k)
        (Eq.sym (π-section (x S.∙ y) k))

  c : Perm n → Perm n → Bool
  c x y = proj₁ (factor x y)

  factors : (x y : Perm n) →
    section x • section y ≈ ι (c x y) • section (x S.∙ y)
  factors x y = proj₂ (factor x y)

  -- The kernel is central, so conjugation gives the trivial action.
  -- The factor set theorem then supplies the cocycle identity.
  private
    φ = trivialAction C₂ (Permutation′-group n)

    isFactorSet : IsFactorSet C₂ (Permutation′-group n) φ c
    isFactorSet = record
      { extension    = extension n
      ; lifting      = section
      ; lifting-cong = λ {x} {y} p → refl' (section-cong {ρ = x} {y} p)
      ; lifting-ε    = refl' section-ε
      ; lifting-proj = π-section
      ; realizes     = λ x b → trans (cleft sym (ι-comm b (section x)))
          (trans assoc (trans (cright inverseʳ) right-unit))
      ; factors      = factors
      }

  cocycle : CE.Cocycle C₂ (Permutation′-group n)
  cocycle = record
    { c       = c
    ; c-cong  = F.f-cong
    ; c-εˡ    = F.f-εˡ
    ; c-εʳ    = F.f-εʳ
    ; cocycle = F.cocycle
    }
    where
    module F = IsNormalisedCocycle
      (isFactorSet⇒isNormalisedCocycle C₂ (Permutation′-group n) φ
        {f = c} isFactorSet)

------------------------------------------------------------------------
-- (a , x) ∙ (b , y) = ((a xor b) xor c x y , x ∙ y)

Spin : ℕ → Group 0ℓ 0ℓ
Spin n = CE.group C₂ (Permutation′-group n) cocycle
