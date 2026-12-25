{-# OPTIONS --cubical-compatible --safe #-}

open import Data.Bool.Base using (Bool)
open import Data.Nat.Base using (ℕ)
module Typed.Makary.Diagonal.Calculus (κ₀ : ℕ) (aff : Bool) where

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

open import Typed.Makary.Syntactics κ₀ aff
open import Typed.Makary.Units κ₀ aff
open import Typed.Makary.Reasoning κ₀ aff
open import Typed.Makary.Powers κ₀ aff
open import Typed.Makary.Inverse κ₀ aff using (_⁻¹ ; module Inv)

open import Typed.Makary.Linear.Base κ₀ aff hiding (s)
open import Typed.Makary.Linear.Steps κ₀ aff
open import Typed.Makary.Diagonal.LocalT κ₀ aff
open import Typed.Makary.Diagonal.Phase κ₀ aff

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


-- The positive spelling in the public rules agrees with the parity
-- representative used in the normalisation proof.
rev-shift : (w : Circuit n) → rev (w ↑) ≡ rev w ↑
rev-shift [ g ]ʷ = Eq.refl
rev-shift ε = Eq.refl
rev-shift (w • v) = Eq.cong₂ _•_ (rev-shift v) (rev-shift w)

rev-r : (v : NZ n) → rev (r v) ≡ r v ⁻¹
rev-r e₀ = Eq.refl
rev-r (cx v) = Eq.cong (_• CNOT) (Eq.trans (rev-shift (r v))
  (Eq.trans (Eq.cong _↑ (rev-r v)) (Eq.sym (⁻¹-↑ (r v)))))
rev-r (sw v) = Eq.cong (_• SWAP) (Eq.trans (rev-shift (r v))
  (Eq.trans (Eq.cong _↑ (rev-r v)) (Eq.sym (⁻¹-↑ (r v)))))

spell : (v : NZ n) → n ⊢ Pz v ≈ parity v
spell e₀ = Width.trans Width.left-unit Width.right-unit
spell (sw v) = Width.trans (P-sw v) (lift (spell v))
spell (cx v) = Width.trans (P-cx v) (Width.front _ _ (Width.refl' _ (Eq.cong _↑ (Eq.sym (rev-r v)))))
