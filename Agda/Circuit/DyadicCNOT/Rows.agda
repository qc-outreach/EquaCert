{-# OPTIONS --cubical-compatible --safe #-}

open import Data.Bool.Base using (Bool)
open import Data.Nat.Base using (ℕ)
module Circuit.DyadicCNOT.Rows (κ₀ : ℕ) (aff : Bool) where

open import Data.Bool using (Bool ; true ; false ; _xor_ ; if_then_else_)
open import Data.Bool.Properties using (xor-same ; xor-identityʳ)
open import Data.Fin using (toℕ)
open import Data.List using (List ; [] ; _∷_ ; _++_)
open import Data.Nat using (ℕ ; zero ; suc ; _%_) renaming (_+_ to _+ℕ_)
open import Data.Nat.DivMod using (_mod_ ; m%n<n)
open import Data.Fin.Properties using (toℕ-fromℕ<)
open import Data.Product using (_×_ ; _,_ ; proj₁ ; proj₂)
open import Data.Vec using (Vec ; [] ; _∷_ ; head ; tail ; replicate ; zipWith)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_)
open import Word.Base using (Word ; [_]ʷ ; ε ; _•_ ; _^_)

open import Notations using (₁₊ ; ₂₊)

open import Circuit.DyadicCNOT.Semantics κ₀
open import Circuit.DyadicCNOT.Syntactics κ₀ aff hiding (M)
open import Circuit.DyadicCNOT.Interpretation κ₀ aff
open import Circuit.DyadicCNOT.Soundness κ₀ aff using (sound)
open import Circuit.DyadicCNOT.Reasoning κ₀ aff
open import Circuit.DyadicCNOT.Powers κ₀ aff
open import Circuit.DyadicCNOT.Evaluation κ₀ aff
open import Circuit.DyadicCNOT.Linear.Base κ₀ aff
open import Circuit.DyadicCNOT.Linear.Steps κ₀ aff using (LNF ; lnf)
open import Circuit.DyadicCNOT.Linear.Semantics κ₀ aff using (dot)
open import Circuit.DyadicCNOT.Linear.Completeness κ₀ aff using (linear-complete)
open import Circuit.DyadicCNOT.Diagonal.Phase κ₀ aff
open import Circuit.DyadicCNOT.Diagonal.Calculus κ₀ aff

private variable n : ℕ

-- What a linear generator does to a vector.
lmap : LGen n → Bits n → Bits n
lmap cnot   (t ∷ c ∷ v) = (c xor t) ∷ c ∷ v
lmap swap   (a ∷ b ∷ v) = b ∷ a ∷ v
lmap (y ↥ₗ) (a ∷ v)     = a ∷ lmap y v

lmapʷ : Word (LGen n) → Bits n → Bits n
lmapʷ [ y ]ʷ  v = lmap y v
lmapʷ ε       v = v
lmapʷ (w • u) v = lmapʷ w (lmapʷ u v)

------------------------------------------------------------------------
-- Permutations of basis states without phase

PS : Circuit n → (Bits n → Bits n) → Set
PS {n} w f = (x : Bits n) → ⟦ w ⟧ x ≡ (f x , 𝟘)

PS-ext : ∀ {w : Circuit n} {f g} → PS w f → (∀ x → f x ≡ g x) → PS w g
PS-ext d e x = Eq.trans (d x) (Eq.cong (_, 𝟘) (e x))

PS-• : ∀ {a b : Circuit n} {f g} → PS a f → PS b g → PS (a • b) (λ x → f (g x))
PS-• {a = a} {b} {f} {g} da db x =
  Eq.trans (⟦⟧-• a b x)
    (Eq.trans (Eq.cong (λ p → proj₁ (⟦ a ⟧ (proj₁ p)) , proj₂ p + proj₂ (⟦ a ⟧ (proj₁ p))) (db x))
              (Eq.cong (λ p → proj₁ p , 𝟘 + proj₂ p) (da (g x))))

PS-ε : PS {n} ε (λ x → x)
PS-ε x = ⟦⟧-ε x

PS-↑ : ∀ {a : Circuit n} {f} → PS a f → PS (a ↑) (λ v → head v ∷ f (tail v))
PS-↑ {a = a} d (b ∷ x) = Eq.trans (up-word a (b ∷ x)) (Eq.cong (λ p → b ∷ proj₁ p , proj₂ p) (d x))

PS-ι : (y : LGen n) → PS [ ι y ]ʷ (lmap y)
PS-ι cnot     (t ∷ c ∷ v) = ⟦⟧-gen CNOT-gen (t ∷ c ∷ v)
PS-ι swap     (a ∷ b ∷ v) = ⟦⟧-gen SWAP-gen (a ∷ b ∷ v)
PS-ι (y ↥ₗ)   (a ∷ v)     = PS-↑ {a = [ ι y ]ʷ} (PS-ι y) (a ∷ v)

PS-⌊⌋ : (L : Word (LGen n)) → PS ⌊ L ⌋ (lmapʷ L)
PS-⌊⌋ [ y ]ʷ  = PS-ι y
PS-⌊⌋ ε       = PS-ε
PS-⌊⌋ (w • u) = PS-• {a = ⌊ w ⌋} {⌊ u ⌋} (PS-⌊⌋ w) (PS-⌊⌋ u)

-- Linear circuits fix 0.
lmapʷ-zero : (L : Word (LGen n)) → lmapʷ L (replicate n false) ≡ replicate n false
lmapʷ-zero [ y ]ʷ  = lmap-zero y
  where
  lmap-zero : ∀ {n} (y : LGen n) → lmap y (replicate n false) ≡ replicate n false
  lmap-zero cnot     = Eq.refl
  lmap-zero swap     = Eq.refl
  lmap-zero (y ↥ₗ)   = Eq.cong (false ∷_) (lmap-zero y)
lmapʷ-zero ε       = Eq.refl
lmapʷ-zero (w • u) = Eq.trans (Eq.cong (lmapʷ w) (lmapʷ-zero u)) (lmapʷ-zero w)

-- The row of T conjugated by a linear circuit.
rowT : NZ (₁₊ n) → Word (LGen (₁₊ n)) → NZ (₁₊ n)
rowT ℓ L = LNF.row (lnf (rL ℓ • revL L))

-- A linear circuit carries a phase gate across.
L-conj : (ℓ : NZ (₁₊ n)) (L : Word (LGen (₁₊ n))) →
         (₁₊ n) ⊢ ⌊ L ⌋ • P ℓ ≈ P (rowT ℓ L) • ⌊ L ⌋
L-conj {n} ℓ L = sym (begin
  P (rowT ℓ L) • ⌊ L ⌋
    ≈⟨ front _ (sym (phase-conj M)) ⟩
  (⌊ M ⌋ ⁻¹ • T • ⌊ M ⌋) • ⌊ L ⌋
    ≈⟨ front _ (cong M⁻¹≈ (back T M≈)) ⟩
  ((⌊ L ⌋ • r ℓ ⁻¹) • T • (r ℓ • ⌊ L ⌋ ⁻¹)) • ⌊ L ⌋
    ≈⟨ by-passoc (((□ • □) • □ • (□ • □)) • □) (□ • (□ • □ • □) • (□ • □)) Eq.refl ⟩
  ⌊ L ⌋ • (r ℓ ⁻¹ • T • r ℓ) • (⌊ L ⌋ ⁻¹ • ⌊ L ⌋)
    ≈⟨ back _ (trans (back _ (Inv.inverseˡ (₁₊ n))) right-unit) ⟩
  ⌊ L ⌋ • P ℓ ∎)
  where
  open Width (₁₊ n)
  M = rL ℓ • revL L
  M≈ : (₁₊ n) ⊢ ⌊ M ⌋ ≈ r ℓ • ⌊ L ⌋ ⁻¹
  M≈ = cong (refl' (Eq.sym (r-⌊⌋ ℓ))) (rev-⁻¹ L)
  M⁻¹≈ : (₁₊ n) ⊢ ⌊ M ⌋ ⁻¹ ≈ ⌊ L ⌋ • r ℓ ⁻¹
  M⁻¹≈ = trans (Inv.⁻¹-cong (₁₊ n) M≈) (front _ (Inv.⁻¹-involutive (₁₊ n)))
