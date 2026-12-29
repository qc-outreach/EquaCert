{-# OPTIONS --cubical-compatible --safe #-}

open import Data.Bool.Base using (Bool)
open import Data.Nat.Base using (ℕ)
module Circuit.DyadicCNOT.Diagonal.Calculus (κ₀ : ℕ) (aff : Bool) where

open import Data.Bool using (Bool ; true ; false)
open import Data.List using (List ; [] ; _∷_ ; _++_ ; map ; foldr)
open import Data.Nat using (ℕ ; zero ; suc ; _+_ ; _*_ ; _%_ ; _<ᵇ_)
open import Data.Nat.Properties using (*-comm)
open import Data.Product using (_×_ ; _,_ ; proj₁ ; proj₂)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_)
open import Relation.Nullary using (yes ; no)
open import Word.Base using (Word ; [_]ʷ ; ε ; _•_ ; _^_)

open import Notations using (₁₊ ; ₂₊)

open import Circuit.DyadicCNOT.Syntactics κ₀ aff
open import Circuit.DyadicCNOT.Units κ₀ aff
open import Circuit.DyadicCNOT.Reasoning κ₀ aff
open import Circuit.DyadicCNOT.Powers κ₀ aff
open import Circuit.DyadicCNOT.Inverse κ₀ aff using (_⁻¹ ; module Inv)

open import Circuit.DyadicCNOT.Linear.Base κ₀ aff hiding (s)
open import Circuit.DyadicCNOT.Linear.Steps κ₀ aff
open import Circuit.DyadicCNOT.Diagonal.LocalT κ₀ aff
open import Circuit.DyadicCNOT.Diagonal.Phase κ₀ aff

private
  variable
    n : ℕ

------------------------------------------------------------------------
-- Rows and phase gates at every width

liftNZ : NZ n → NZ (₁₊ n)
liftNZ {suc m} ℓ = sw ℓ

Pz : NZ n → Circuit n
Pz {suc m} ℓ = P ℓ

------------------------------------------------------------------------
-- Products of phase gates

PE : ℕ → Set
PE n = List (NZ n × ℕ)

prod : PE n → Circuit n
prod []             = ε
prod ((ℓ , k) ∷ pe) = Pz ℓ ^ k • prod pe

Pz-comm : (ℓ ℓ' : NZ n) → n ⊢ Pz ℓ • Pz ℓ' ≈ Pz ℓ' • Pz ℓ
Pz-comm {suc m} ℓ ℓ' = P-comm ℓ ℓ'

Pz-order : (ℓ : NZ n) → n ⊢ Pz ℓ ^ M ≈ ε
Pz-order {suc m} ℓ = begin
  (r ℓ ⁻¹ • T • r ℓ) ^ M      ≈⟨ Pow.pow-conj (₁₊ m) (r ℓ) T M ⟩
  r ℓ ⁻¹ • T ^ M • r ℓ        ≈⟨ back _ (front _ (ax F₁)) ⟩
  r ℓ ⁻¹ • ε • r ℓ            ≈⟨ back _ left-unit ⟩
  r ℓ ⁻¹ • r ℓ                ≈⟨ Inv.inverseˡ (₁₊ m) ⟩
  ε                           ∎
  where open Width (₁₊ m)

private
  entry-comm : (ℓ : NZ n) (a : ℕ) (pe : PE n) → n ⊢ Pz ℓ ^ a • prod pe ≈ prod pe • Pz ℓ ^ a
  entry-comm {n} ℓ a []              = trans right-unit (sym left-unit)
    where open Width n
  entry-comm {n} ℓ a ((ℓ' , b) ∷ pe) =
    slide (Pow.pow-comm₂ n a b (Pz-comm ℓ ℓ')) (entry-comm ℓ a pe)
    where open Width n

prod-comm : (pe pe' : PE n) → n ⊢ prod pe • prod pe' ≈ prod pe' • prod pe
prod-comm {n} []             pe' = trans left-unit (sym right-unit)
  where open Width n
prod-comm {n} ((ℓ , a) ∷ pe) pe' = begin
  (Pz ℓ ^ a • prod pe) • prod pe'      ≈⟨ assoc ⟩
  Pz ℓ ^ a • prod pe • prod pe'        ≈⟨ back _ (prod-comm pe pe') ⟩
  Pz ℓ ^ a • prod pe' • prod pe        ≈⟨ sym assoc ⟩
  (Pz ℓ ^ a • prod pe') • prod pe      ≈⟨ front _ (entry-comm ℓ a pe') ⟩
  (prod pe' • Pz ℓ ^ a) • prod pe      ≈⟨ assoc ⟩
  prod pe' • Pz ℓ ^ a • prod pe        ∎
  where open Width n

prod-++ : (pe pe' : PE n) → n ⊢ prod (pe ++ pe') ≈ prod pe • prod pe'
prod-++ {n} []             pe' = sym left-unit
  where open Width n
prod-++ {n} ((ℓ , a) ∷ pe) pe' = trans (back _ (prod-++ pe pe')) (sym assoc)
  where open Width n

------------------------------------------------------------------------
-- Shifts and conjugates

liftE : NZ n × ℕ → NZ (₁₊ n) × ℕ
liftE (ℓ , k) = liftNZ ℓ , k

Pz-↑ : (ℓ : NZ n) → (₁₊ n) ⊢ (Pz ℓ) ↑ ≈ Pz (liftNZ ℓ)
Pz-↑ {suc m} ℓ = Width.sym (P-sw ℓ)

prod-↑ : (pe : PE n) → (₁₊ n) ⊢ (prod pe) ↑ ≈ prod (map liftE pe)
prod-↑ {n} []             = refl
  where open Width (₁₊ n)
prod-↑ {n} ((ℓ , k) ∷ pe) =
  cong (trans (refl' (↑-pow (Pz ℓ) k)) (Pow.pow-cong (₁₊ n) k (Pz-↑ ℓ))) (prod-↑ pe)
  where open Width (₁₊ n)

private
  -- T commutes with the letters the row step emits.
  T-K : (k : Word (KLet (₁₊ n))) → (₁₊ n) ⊢ T • ⟪ k ⟫ ≈ ⟪ k ⟫ • T
  T-K [ kup y ]ʷ = T-↑ [ ι y ]ʷ
  T-K [ kcx ]ʷ   = T-CX01
  T-K {n} ε       = Width.slide-ε (₁₊ n)
  T-K {n} (w • v) = Width.slide (₁₊ n) (T-K w) (T-K v)

  ι⁻¹ : (y : LGen n) → n ⊢ [ ι y ]ʷ ⁻¹ ≈ [ ι y ]ʷ
  ι⁻¹ {n} y = Width.sym (Inv.inverseʳ-unique n (ι-invol y))

Pz-conj : (y : LGen n) (ℓ : NZ n) → n ⊢ [ ι y ]ʷ • Pz ℓ • [ ι y ]ʷ ≈ Pz (ℓ ⋆ y)
Pz-conj {suc m} y ℓ = begin
  [ ι y ]ʷ • (r ℓ ⁻¹ • T • r ℓ) • [ ι y ]ʷ
    ≈⟨ by-passoc (□ • (□ • □ • □) • □) (□ • □ • □ • □ • □) Eq.refl ⟩
  [ ι y ]ʷ • r ℓ ⁻¹ • T • r ℓ • [ ι y ]ʷ
    ≈⟨ front _ (sym (ι⁻¹ y)) ⟩
  [ ι y ]ʷ ⁻¹ • r ℓ ⁻¹ • T • r ℓ • [ ι y ]ʷ
    ≈⟨ by-passoc (□ • □ • □ • □ • □) ((□ • □) • □ • □ • □) Eq.refl ⟩
  (r ℓ • [ ι y ]ʷ) ⁻¹ • T • r ℓ • [ ι y ]ʷ
    ≈⟨ cong (Inv.⁻¹-cong (₁₊ m) (r-step ℓ y)) (back T (r-step ℓ y)) ⟩
  (K • r ℓ') ⁻¹ • T • K • r ℓ'
    ≈⟨ by-passoc ((□ • □) • □ • □ • □) (□ • (□ • □ • □) • □) Eq.refl ⟩
  r ℓ' ⁻¹ • (K ⁻¹ • T • K) • r ℓ'
    ≈⟨ back _ (front _ cancel-K) ⟩
  r ℓ' ⁻¹ • T • r ℓ' ∎
  where
  open Width (₁₊ m)
  K  = ⟪ rk ℓ y ⟫
  ℓ' = ℓ ⋆ y
  cancel-K : (₁₊ m) ⊢ K ⁻¹ • T • K ≈ T
  cancel-K = trans (back _ (T-K (rk ℓ y)))
               (trans (sym assoc) (trans (front _ (Inv.inverseˡ (₁₊ m))) left-unit))


-- Conjugate a parity phase one generator at a time. This identifies
-- Figure 1's fan of CNOTs with the parity representative used internally.
open import Word.Base using (wmap)

row-of : NZ n → Word (LGen n) → NZ n
row-of v ε = v
row-of v [ y ]ʷ = v ⋆ y
row-of v (a • b) = row-of (row-of v a) b

fan-conj : (v : NZ n) (w : Word (LGen n)) →
    n ⊢ rev ⌊ w ⌋ • Pz v • ⌊ w ⌋ ≈ Pz (row-of v w)
fan-conj v ε = Width.trans Width.left-unit Width.right-unit
fan-conj v [ y ]ʷ = Pz-conj y v
fan-conj {n} v (a • b) = trans
  (by-passoc ((□ • □) • □ • □ • □) (□ • (□ • □ • □) • □) Eq.refl)
  (trans (back _ (front _ (fan-conj v a))) (fan-conj (row-of v a) b))
  where open Width n

up-row : (i : NZ (₁₊ n) → NZ (₂₊ n)) →
  (∀ v y → (i v ⋆ (y ↥ₗ)) ≡ i (v ⋆ y)) → ∀ v w →
  row-of (i v) (wmap _↥ₗ w) ≡ i (row-of v w)
up-row i h v ε = Eq.refl
up-row i h v [ y ]ʷ = h v y
up-row i h v (a • b) = Eq.trans (Eq.cong (λ u → row-of u (wmap _↥ₗ b)) (up-row i h v a))
                               (up-row i h (row-of v a) b)

fan-row : (v : NZ (₁₊ n)) → row-of e₀ (fan v) ≡ cx v
fan-row e₀ = Eq.refl
fan-row (sw v) rewrite up-row sw (λ _ _ → Eq.refl) e₀ (fan v) | fan-row v = Eq.refl
fan-row (cx v) rewrite up-row cx (λ _ _ → Eq.refl) e₀ (fan v) | fan-row v = Eq.refl

spell : (v : NZ n) → n ⊢ Pz v ≈ parity v
spell e₀ = Width.trans Width.left-unit Width.right-unit
spell (sw v) = Width.trans (P-sw v) (lift (spell v))
spell {n} (cx v) = sym (trans (back _ (front _ (sym (trans left-unit right-unit))))
  (trans (fan-conj e₀ (fan v)) (refl' (Eq.cong Pz (fan-row v)))))
  where open Width n
