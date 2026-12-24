------------------------------------------------------------------------
-- Presentations of groups
--
-- The central extension 1 → C₂ → S̃ₙ → Sₙ → 1
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

module Examples.Groups.Double-Cover-Symmetric.Extension where

open import Algebra.Bundles using (AbelianGroup ; CommutativeRing ; Group)
open import Data.Bool.Base using (Bool ; false ; true ; _xor_)
open import Data.Bool.Properties using (xor-∧-commutativeRing)
open import Data.Empty using (⊥-elim)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_ ; _×_ ; ∃)
open import Data.Sum.Base using (_⊎_ ; inj₁ ; inj₂)
open import Examples.Groups.Double-Cover-Symmetric.Clifford
  public using (z≉ε)
open import Examples.Groups.Double-Cover-Symmetric.Lifting
  using (_≈±_ ; same-fibre)
open import Examples.Groups.Double-Cover-Symmetric.Projection
open import Examples.Groups.Double-Cover-Symmetric.Syntactics
open import Examples.Groups.Symmetric.Semantics
  using (Perm ; Permutation′-group)
open import ForStdlib.Algebra.Construct.Extension using (Extension)
open import ForStdlib.Algebra.Morphism.Consequences
  using (isMonoidHomomorphism⇒isGroupHomomorphism)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_)
open import Relation.Nullary using (¬_)
open import Word.Base using (ε ; _•_)

------------------------------------------------------------------------
-- The central copy of C₂

C₂ : AbelianGroup 0ℓ 0ℓ
C₂ = CommutativeRing.+-abelianGroup xor-∧-commutativeRing

ι : ∀ {n} → Bool → Circuit n
ι false = ε
ι true  = z

module _ {n : ℕ} where
  open Theory n
  private module S = Group (Permutation′-group n)

  ι-comm : ∀ b (w : Circuit n) → ι b • w ≈ w • ι b
  ι-comm false w = trans left-unit (sym right-unit)
  ι-comm true  w = z-comm w

  ι-xor : ∀ a b → ι (a xor b) ≈ ι a • ι b
  ι-xor false b     = sym left-unit
  ι-xor true  false = sym right-unit
  ι-xor true  true  = sym (axiom (srel z²))

  ι-injective : ∀ {a b} → ι a ≈ ι b → a ≡ b
  ι-injective {false} {false} _ = Eq.refl
  ι-injective {false} {true}  p = ⊥-elim (z≉ε (sym p))
  ι-injective {true}  {false} p = ⊥-elim (z≉ε p)
  ι-injective {true}  {true}  _ = Eq.refl

  π-ι : ∀ b → π (ι b) ≈ₚ S.ε
  π-ι false = λ _ → Eq.refl
  π-ι true  = π-z

  ----------------------------------------------------------------------
  -- Exactly two lifts. In particular no word is fixed by z.

  distinct : (w : Circuit n) → ¬ (z • w ≈ w)
  distinct w p = z≉ε (•-cancelʳ (trans p (sym left-unit)))

  difference : ∀ {w v : Circuit n} → π w ≈ₚ π v →
               ∃ λ b → w ≈ ι b • v
  difference {w} {v} p with same-fibre {w = w} {v} p
  ... | inj₁ q = false , trans q (sym left-unit)
  ... | inj₂ q = true  , q

  two-lifts : (ρ : Perm n) → ∃ λ w →
    (π w ≈ₚ ρ) × (π (z • w) ≈ₚ ρ) × ¬ (z • w ≈ w) ×
    (∀ v → π v ≈ₚ ρ → v ≈± w)
  two-lifts ρ = section ρ , π-section ρ , π-section ρ ,
    distinct (section ρ) , λ v p → same-fibre {w = v} {section ρ}
      (λ k → Eq.trans (p k) (Eq.sym (π-section ρ k)))

  kernel : (w : Circuit n) → π w ≈ₚ S.ε → w ≈ ε ⊎ w ≈ z
  kernel w p with same-fibre {w = w} {ε} p
  ... | inj₁ q = inj₁ q
  ... | inj₂ q = inj₂ (trans q right-unit)

------------------------------------------------------------------------
-- Exactness, packaged for the extension constructions

extension : ∀ n → Extension (AbelianGroup.group C₂) (Permutation′-group n)
extension n = record
  { total           = Cover n
  ; incl            = ι
  ; proj            = π
  ; incl-homo       = isMonoidHomomorphism⇒isGroupHomomorphism
      (AbelianGroup.group C₂) (Cover n) record
        { isMagmaHomomorphism = record
          { isRelHomomorphism = record { cong = λ { Eq.refl → refl } }
          ; homo = ι-xor }
        ; ε-homo = refl }
  ; proj-homo       = π-hom
  ; incl-injective  = ι-injective
  ; proj-surjective = λ ρ → section ρ , π-section ρ
  ; proj-kills-incl = π-ι
  ; ker⊆im-incl     = exact
  }
  where
  open Theory n

  exact : ∀ w → π w ≈ₚ Group.ε (Permutation′-group n) →
          ∃ λ b → ι b ≈ w
  exact w p with kernel w p
  ... | inj₁ q = false , sym q
  ... | inj₂ q = true  , sym q
