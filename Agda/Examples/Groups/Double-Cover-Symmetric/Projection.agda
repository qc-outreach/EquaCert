------------------------------------------------------------------------
-- Presentations of groups
--
-- The projection to permutations and a choice of lift for each one
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

module Examples.Groups.Double-Cover-Symmetric.Projection where

open import Algebra.Bundles using (Group)
open import Algebra.Morphism.Structures using (module GroupMorphisms)
open import Data.Empty using (⊥-elim)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_ ; proj₁ ; proj₂)
open import Examples.Groups.Double-Cover-Symmetric.Syntactics
open import Examples.Groups.Symmetric.Completeness using (completeness)
open import Examples.Groups.Symmetric.Semantics
  using (Perm ; Permutation′-group)
open import ForStdlib.Algebra.Morphism.Consequences
  using (isMonoidHomomorphism⇒isGroupHomomorphism)
open import Function.Definitions using (Surjective)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_)
open import Relation.Nullary using (yes ; no)
open import Word.Base using ([_]ʷ ; ε ; _•_ ; _ʷ ; wmap)

import Examples.Groups.Symmetric.Interpretation as SI
import Examples.Groups.Symmetric.Normalization as N
import Examples.Groups.Symmetric.Soundness as SS
import Examples.Groups.Symmetric.Surjectivity as Surj
import Examples.Groups.Symmetric.Syntactics as S
import Normalization.NormalForm.Setoid as NF
import Presentation.Base as PB
import Presentation.Properties as PP

private
  variable
    n : ℕ

------------------------------------------------------------------------
-- Erasing the central generator recovers the Coxeter relations.

erase₀ : Gen n → S.Circuit n
erase₀ z-gen = ε
erase₀ t-gen = S.σ
erase₀ (g ↥) = erase₀ g S.↑

erase : Circuit n → S.Circuit n
erase = erase₀ ʷ

erase-liftᵍ : (g : S.Gen n) → erase₀ (liftᵍ g) ≡ [ g ]ʷ
erase-liftᵍ S.σ-gen = Eq.refl
erase-liftᵍ (g S.↥) = Eq.cong S._↑ (erase-liftᵍ g)

private
  erase-↑ : (w : Circuit n) → erase (w ↑) ≡ (erase w S.↑)
  erase-↑ [ g ]ʷ  = Eq.refl
  erase-↑ ε       = Eq.refl
  erase-↑ (u • v) = Eq.cong₂ _•_ (erase-↑ u) (erase-↑ v)

  erase-ax : ∀ {w v} → n VRel, w === v →
             PB._≈_ (n S.VRel,_===_) (erase w) (erase v)
  erase-ax (srel order)       = PB.axiom (S.srel S.order)
  erase-ax (srel yang-baxter) = PB.axiom (S.srel S.yang-baxter)
  erase-ax (srel z²)          = PB.left-unit
  erase-ax (srel central)     = PB.trans PB.left-unit (PB.sym PB.right-unit)
  erase-ax z↑=z               = PB.refl
  erase-ax (comm₂ g) rewrite erase-liftᵍ g =
    PB.trans (PB.axiom (S.comm₂ S.σ-gate g)) (PB.sym PB.left-unit)
  erase-ax (cong↑ {w = w} {v} p) rewrite erase-↑ w | erase-↑ v =
    S.lemma-cong↑ _ _ (erase-ax p)

------------------------------------------------------------------------
-- The map to Sₙ, with equality of permutations understood pointwise

infix 4 _≈ₚ_
_≈ₚ_ : Perm n → Perm n → Set
_≈ₚ_ {n} = Group._≈_ (Permutation′-group n)

π : Circuit n → Perm n
π w = SI.⟦ erase w ⟧

π-t : (g : S.Gen n) → π [ liftᵍ g ]ʷ ≈ₚ SI.⟦ g ⟧ᵍ
π-t g rewrite erase-liftᵍ g = λ _ → Eq.refl

π-z : π (z {n}) ≈ₚ Group.ε (Permutation′-group n)
π-z _ = Eq.refl

module _ {n : ℕ} where
  open Theory n using (_≈_)
  open GroupMorphisms (Group.rawGroup (Cover n))
                      (Group.rawGroup (Permutation′-group n))
    using (IsGroupHomomorphism)

  π-cong : ∀ {w v} → w ≈ v → π w ≈ₚ π v
  π-cong p = SS.sound (PP.StarCongruence.fʷ-cong
    (n VRel,_===_) (n S.VRel,_===_) erase₀ erase-ax p)

  π-hom : IsGroupHomomorphism π
  π-hom = isMonoidHomomorphism⇒isGroupHomomorphism (Cover n)
    (Permutation′-group n) record
      { isMagmaHomomorphism = record
        { isRelHomomorphism = record { cong = π-cong }
        ; homo = λ _ _ _ → Eq.refl }
      ; ε-homo = λ _ → Eq.refl }

------------------------------------------------------------------------
-- A section on words, then on permutations

lift : S.Circuit n → Circuit n
lift = wmap liftᵍ

erase-lift : (w : S.Circuit n) → erase (lift w) ≡ w
erase-lift [ i ]ʷ  = erase-liftᵍ i
erase-lift ε       = Eq.refl
erase-lift (u • v) = Eq.cong₂ _•_ (erase-lift u) (erase-lift v)

-- Choose the Coxeter normal form before lifting. This makes the
-- choice depend only on the permutation. At the identity choose ε.
module _ {n : ℕ} where
  private
    open NF.NormalForm (N.nfp'-t n)
      using (nf ; inv-nf ; nf-cong ; nf-injective ; inv-nf∘nf=id)

    rep : N.NF n → S.Circuit n
    rep a with N.deceq {n} a (nf ε)
    ... | yes _ = ε
    ... | no  _ = inv-nf a

    rep-ok : (w : S.Circuit n) →
             PB._≈_ (n S.VRel,_===_) (rep (nf w)) w
    rep-ok w with N.deceq {n} (nf w) (nf ε)
    ... | yes p = PB.sym (nf-injective p)
    ... | no  _ = inv-nf∘nf=id

    rep-ε : rep (nf ε) ≡ ε
    rep-ε with N.deceq {n} (nf ε) (nf ε)
    ... | yes _ = Eq.refl
    ... | no  p = ⊥-elim (p Eq.refl)

    word : Perm n → S.Circuit n
    word ρ = proj₁ (Surj.go n ρ)

    ok : (ρ : Perm n) → SI.⟦ word ρ ⟧ ≈ₚ ρ
    ok ρ = proj₂ (Surj.go n ρ)

  section : Perm n → Circuit n
  section ρ = lift (rep (nf (word ρ)))

  section-cong : ∀ {ρ τ : Perm n} → ρ ≈ₚ τ → section ρ ≡ section τ
  section-cong {ρ} {τ} p = Eq.cong (λ a → lift (rep a))
    (nf-cong (completeness {x = word ρ} {y = word τ} λ k →
      Eq.trans (ok ρ k) (Eq.trans (p k) (Eq.sym (ok τ k)))))

  section-ε : section (Group.ε (Permutation′-group n)) ≡ ε
  section-ε = Eq.cong lift (Eq.trans (Eq.cong rep
    (nf-cong (completeness {x = word e} {y = ε} (ok e)))) rep-ε)
    where e = Group.ε (Permutation′-group n)

  π-section : (ρ : Perm n) → π (section ρ) ≈ₚ ρ
  π-section ρ rewrite erase-lift (rep (nf (word ρ))) =
    λ k → Eq.trans (SS.sound (rep-ok (word ρ)) k) (ok ρ k)

surjective : Surjective (Theory._≈_ n) _≈ₚ_ π
surjective ρ = section ρ , λ p k →
  Eq.trans (π-cong p k) (π-section ρ k)
