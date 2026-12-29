{-# OPTIONS --safe --cubical-compatible #-}
open import Data.Bool.Base using (Bool) renaming (T to IsAffine)
open import Data.Nat.Base using (ℕ)
module Circuit.DyadicCNOT.Syntactics (κ₀ : ℕ) (aff : Bool) where

-- Figure 3 in operator order (rightmost letter acts first).
-- T denotes R at level κ₀ + 2. Positive spelling as in Appendix A.
open import Data.Nat.Base using (suc ; _∸_ ; _≤_)
open import Data.Unit.Base using (tt)
open import Word.Base using (Word ; [_]ʷ ; ε ; _•_ ; _^_ ; WRel)
open import Notations using (₁₊ ; ₂₊ ; ₃₊)
open import Circuit.DyadicCNOT.Precision κ₀ public
open import Circuit.DyadicCNOT.Letters κ₀ aff public
open import Circuit.DyadicCNOT.Linear.Base κ₀ aff using (NZ ; e₀ ; sw ; cx ; r)
open import Relation.Binary.PropositionalEquality as E using (_≡_)
import Circuit.Prop
import Presentation.Base as PB
private module SC = Circuit.Prop Gate SWAP-gate
private variable n m : ℕ

rev : Circuit n → Circuit n
rev [ g ]ʷ = [ g ]ʷ
rev ε = ε
rev (u • v) = rev v • rev u

-- Figure 1. Each selected control targets the *same* bottom wire.
-- Route the target past one control, restoring the routing afterwards.
-- Higher controls act first, i.e. in increasing diagram wire order.
open import Word.Base using (wmap)
open import Circuit.DyadicCNOT.Linear.Base κ₀ aff using (LGen ; swap ; cnot ; _↥ₗ ; ⌊_⌋)

fan : NZ n → Word (LGen (suc n))
fan e₀ = [ cnot ]ʷ
fan (sw v) = [ swap ]ʷ • wmap _↥ₗ (fan v) • [ swap ]ʷ
fan (cx v) = [ cnot ]ʷ • [ swap ]ʷ • wmap _↥ₗ (fan v) • [ swap ]ʷ

parity : NZ n → Circuit n
parity e₀ = T
parity (sw v) = parity v ↑
parity (cx v) = rev ⌊ fan v ⌋ • T • ⌊ fan v ⌋

weight : NZ n → ℕ
weight e₀ = 1
weight (sw v) = weight v
weight (cx v) = suc (weight v)

-- Enumerate each nonempty submask once. With the first wire selected
-- the possibilities are its singleton, omission, or another selected wire.
cube proper : NZ n → (NZ n → Circuit m) → Circuit m
cube e₀ f = f e₀
cube (sw v) f = cube v (λ w → f (sw w))
cube (cx v) f = f e₀ • cube v (λ w → f (sw w)) • cube v (λ w → f (cx w))
proper e₀ f = ε
proper (sw v) f = proper v (λ w → f (sw w))
proper (cx v) f = f e₀ • cube v (λ w → f (sw w)) • proper v (λ w → f (cx w))

-- Section 3.2 and Figure 3. The diagram has top wire 0, represented
-- here by the most significant bit. At a fixed weight, earlier choices
-- have a larger mask. Rightmost acts first, so store higher layers first
-- and smaller masks first within each layer.
open import Data.List.Base using (List ; [] ; _∷_)
open import Data.Nat.Base using (_<ᵇ_ ; _+_)
open import Data.Bool.Base using (true ; false)

mask : NZ n → ℕ
mask e₀ = 1
mask (sw v) = mask v + mask v
mask (cx v) = suc (mask v + mask v)

precedes : NZ n → NZ n → Bool
precedes a b with weight b <ᵇ weight a | weight a <ᵇ weight b
... | true | _ = true
... | false | true = false
... | false | false = mask a <ᵇ mask b

place : NZ n → List (NZ n) → List (NZ n)
place a [] = a ∷ []
place a (b ∷ xs) with precedes a b
... | true = a ∷ b ∷ xs
... | false = b ∷ place a xs

gather collect : NZ m → (NZ m → NZ n) → List (NZ n) → List (NZ n)
gather e₀ f xs = place (f e₀) xs
gather (sw v) f xs = gather v (λ w → f (sw w)) xs
gather (cx v) f xs = place (f e₀) (gather v (λ w → f (sw w)) (gather v (λ w → f (cx w)) xs))
collect e₀ f xs = xs
collect (sw v) f xs = collect v (λ w → f (sw w)) xs
collect (cx v) f xs = place (f e₀) (gather v (λ w → f (sw w)) (collect v (λ w → f (cx w)) xs))

emit : (NZ n → Circuit n) → List (NZ n) → Circuit n
emit f [] = ε
emit f (a ∷ xs) = f a • emit f xs

layers : NZ n → (NZ n → Circuit n) → Circuit n
layers s f = emit f (collect s (λ v → v) [])

bound : ℕ → ℕ
bound i = p₂ (suc level ∸ i)

infix 4 _SRel,_===_
data _SRel,_===_ : (n : ℕ) → WRel (Gen n) where
  F₁ : (₁₊ n) SRel, T ^ M === ε
  B₁ : (₂₊ n) SRel, CNOT • CX01 === SWAP • CNOT
  B₂ : (₂₊ n) SRel, CNOT • T ↑ === T ↑ • CNOT
  T₁ : (₃₊ n) SRel, CNOT₂₀ • CNOT • CNOT ↑ === CNOT ↑ • CNOT
  Fᵣ : (s : NZ n) → 2 ≤ weight s → weight s ≤ suc level →
       n SRel, parity s ^ bound (weight s) ===
         layers s (λ t → parity t ^ (M ∸ bound (weight s)))
  D₀ : (a : IsAffine aff) → n SRel, scalar a ^ M === ε
  DX : (a : IsAffine aff) → (₁₊ n) SRel, flip-bit a • flip-bit a === ε
  DXR : (a : IsAffine aff) → (₁₊ n) SRel, flip-bit a • T • flip-bit a • T === scalar a
  BX : (a : IsAffine aff) → (₂₊ n) SRel,
       CNOT • flip-bit a ↑ • CNOT === flip-bit a ↑ • flip-bit a

private module LP = SC.Lift-To-Prop _SRel,_===_
open LP public
  using ( _Prop,_===_ ; σrel ; sym-rule
        ; srel ; cong↑ ; comm₁ ; comm₂ ; comm₃ ; ω↑=ω ; lemma-cong↑
        ; comm-gate₁-w↑ ; comm-gate₂-w↑↑ ; _VRel,_===_ )

infix 4 _⊢_≈_
_⊢_≈_ : (n : ℕ) → Circuit n → Circuit n → Set
n ⊢ w ≈ v = PB._≈_ (n VRel,_===_) w v

swap-order : (₂₊ n) ⊢ SWAP • SWAP ≈ ε
swap-order = LP.σ-invol

swap-braid : (₃₊ n) ⊢ SWAP • SWAP ↑ • SWAP ≈ SWAP ↑ • SWAP • SWAP ↑
swap-braid = LP.yang-baxter

swap-T : (₂₊ n) ⊢ T • SWAP ≈ SWAP • T ↑
swap-T = sym-rule (σ-nat₁ T-gate)

swap-CNOT : (₃₊ n) ⊢ CNOT • SWAP ↑ • SWAP ≈ SWAP ↑ • SWAP • CNOT ↑
swap-CNOT = PB.trans (sym-rule (σ-nat₂ CNOT-gate)) PB.assoc
