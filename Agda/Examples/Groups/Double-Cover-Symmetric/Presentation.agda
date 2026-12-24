------------------------------------------------------------------------
-- Presentations of groups
--
-- Schur's presentation of the double cover of Sₙ (Wan and Wang §2.1).
-- The coordinates of a circuit are its sign relative to the chosen
-- section and its projection π. The latter is the map to Sₙ in the
-- short exact sequence, with kernel {ε , z}.
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

module Examples.Groups.Double-Cover-Symmetric.Presentation where

open import Algebra.Bundles using (Group)
open import Data.Bool.Base using (Bool ; false ; true ; _xor_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (∃ ; _,_ ; proj₁ ; proj₂)
open import Examples.Groups.Double-Cover-Symmetric.Extension public
  using (C₂ ; extension ; ι ; ι-xor ; ι-injective ; ι-comm ; difference
        ; z≉ε ; kernel ; two-lifts)
open import Examples.Groups.Double-Cover-Symmetric.NonSplit public
  using (nonsplit)
open import Examples.Groups.Double-Cover-Symmetric.Projection public
  using (π ; π-t ; π-z ; π-cong ; π-hom ; surjective ; _≈ₚ_
        ; section ; section-cong ; section-ε ; π-section)
open import Examples.Groups.Double-Cover-Symmetric.Semantics public
  using (Spin ; c ; factors)
open import Examples.Groups.Double-Cover-Symmetric.Syntactics public
open import Examples.Groups.Symmetric.Semantics using (Permutation′-group)
open import ForStdlib.Algebra.Morphism.Consequences
  using (isMonoidHomomorphism⇒isGroupHomomorphism)
open import Presentation.Definitions using (_IsPresentationOf_)
open import Word.Base using (ε ; _•_)

import Relation.Binary.PropositionalEquality as Eq
import Relation.Binary.Reasoning.Setoid as SR

module _ {n : ℕ} where
  open Theory n
  open SR (Group.setoid (Cover n))
  private module G = Group (Spin n)

  ----------------------------------------------------------------------
  -- Every circuit has unique coordinates.

  private
    coordinates : (w : Circuit n) → ∃ λ b → w ≈ ι b • section (π w)
    coordinates w = difference {w = w} {section (π w)}
      (λ k → Eq.sym (π-section (π w) k))

  ⟦_⟧ : Circuit n → G.Carrier
  ⟦ w ⟧ = proj₁ (coordinates w) , π w

  build : G.Carrier → Circuit n
  build (b , x) = ι b • section x

  build-⟦⟧ : (w : Circuit n) → w ≈ build ⟦ w ⟧
  build-⟦⟧ w = proj₂ (coordinates w)

  private
    π-build : (p : G.Carrier) → π (build p) ≈ₚ proj₂ p
    π-build (false , x) = π-section x
    π-build (true  , x) = π-section x

    unique : ∀ {w p} → w ≈ build p → ⟦ w ⟧ G.≈ p
    unique {w} {b , x} q = ι-injective (•-cancelʳ (begin
      ι (proj₁ ⟦ w ⟧) • section (π w)  ≈⟨ build-⟦⟧ w ⟨
      w                                 ≈⟨ q ⟩
      ι b • section x                   ≈⟨ cright refl' same ⟨
      ι b • section (π w)               ∎)) , p
      where
      p : π w ≈ₚ x
      p k = Eq.trans (π-cong q k) (π-build (b , x) k)

      same : section (π w) Eq.≡ section x
      same = section-cong {ρ = π w} {x} p

  -- In particular z has coordinates (true , id).
  ⟦ι⟧ : (b : Bool) → ⟦ ι b ⟧ G.≈ (b , Group.ε (Permutation′-group n))
  ⟦ι⟧ b = unique {p = b , Group.ε (Permutation′-group n)}
    (sym (trans (cright refl' section-ε) right-unit))

  sound : ∀ {w v} → w ≈ v → ⟦ w ⟧ G.≈ ⟦ v ⟧
  sound {v = v} p = unique {p = ⟦ v ⟧} (trans p (build-⟦⟧ v))

  complete : ∀ {w v} → ⟦ w ⟧ G.≈ ⟦ v ⟧ → w ≈ v
  complete {w} {v} (q , p) = trans (build-⟦⟧ w)
    (trans (cong (refl' (Eq.cong ι q))
                 (refl' (section-cong {ρ = π w} {π v} p)))
           (sym (build-⟦⟧ v)))

  ----------------------------------------------------------------------
  -- Multiplication of coordinates and the presentation theorem

  private
    product : (p q : G.Carrier) → build p • build q ≈ build (p G.∙ q)
    product (a , x) (b , y) = begin
      (ι a • u) • (ι b • v)          ≈⟨ assoc ⟩
      ι a • u • ι b • v              ≈⟨ cright sym assoc ⟩
      ι a • (u • ι b) • v            ≈⟨ cright cleft ι-comm b u ⟨
      ι a • (ι b • u) • v            ≈⟨ cright assoc ⟩
      ι a • ι b • u • v              ≈⟨ assoc ⟨
      (ι a • ι b) • (u • v)          ≈⟨ cleft ι-xor a b ⟨
      ι (a xor b) • u • v            ≈⟨ cright factors x y ⟩
      ι (a xor b) • ι (c x y) • uv   ≈⟨ assoc ⟨
      (ι (a xor b) • ι (c x y)) • uv ≈⟨ cleft ι-xor (a xor b) (c x y) ⟨
      build ((a , x) G.∙ (b , y))    ∎
      where
      u = section x
      v = section y
      uv = section (proj₂ ((a , x) G.∙ (b , y)))

    homo : ∀ w v → ⟦ w • v ⟧ G.≈ (⟦ w ⟧ G.∙ ⟦ v ⟧)
    homo w v = unique {p = ⟦ w ⟧ G.∙ ⟦ v ⟧}
      (trans (cong (build-⟦⟧ w) (build-⟦⟧ v)) (product ⟦ w ⟧ ⟦ v ⟧))

    unit : ⟦ ε ⟧ G.≈ G.ε
    unit = unique {p = G.ε} (sym (trans left-unit (refl' section-ε)))

  presentation : (n VRel,_===_) IsPresentationOf (Spin n)
  presentation = record
    { gl  = grouplike
    ; ⟦_⟧ = ⟦_⟧
    ; iso = record
      { isGroupMonomorphism = record
        { isGroupHomomorphism = isMonoidHomomorphism⇒isGroupHomomorphism
            (Cover n) (Spin n) record
              { isMagmaHomomorphism = record
                { isRelHomomorphism = record { cong = sound }
                ; homo = homo }
              ; ε-homo = unit }
        ; injective = complete }
      ; surjective = λ p → build p , unique {p = p} }
    }
