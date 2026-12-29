{-# OPTIONS --safe --cubical-compatible #-}
open import Data.Bool.Base using (false)
open import Data.Nat.Base using (ℕ)
module Circuit.DyadicCNOT.WithoutX (κ₀ : ℕ) where

open import Data.List.Base using ([] ; _∷_ ; _++_)
open import Data.Nat.Base using (zero ; suc)
open import Data.Product.Base using (_,_ ; proj₁)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_)
open import Word.Base using (Word ; [_]ʷ ; ε ; _•_)
open import Notations using (₁₊)
open import Circuit.DyadicCNOT.Semantics κ₀
open import Circuit.DyadicCNOT.Syntactics κ₀ false
open import Circuit.DyadicCNOT.Interpretation κ₀ false using (⟦_⟧)
open import Circuit.DyadicCNOT.Soundness κ₀ false using (sound)
open import Circuit.DyadicCNOT.Reasoning κ₀ false
open import Circuit.DyadicCNOT.Evaluation κ₀ false
open import Circuit.DyadicCNOT.Linear.Base κ₀ false
open import Circuit.DyadicCNOT.Linear.Completeness κ₀ false using (linear-complete)
open import Circuit.DyadicCNOT.Diagonal.Calculus κ₀ false
open import Circuit.DyadicCNOT.Rows κ₀ false
open import Circuit.DyadicCNOT.Diagonal.Table κ₀ false using (read-prod)
open import Circuit.DyadicCNOT.Diagonal.Kernel κ₀ false using (diagonal-complete)

private variable n m : ℕ

-- No translation or scalar generators occur in this signature.
data Kind : ℕ → Set where
  kT : NZ n → Kind n
  kL : LGen n → Kind n

shiftK : Kind n → Kind (₁₊ n)
shiftK (kT ℓ) = kT (liftNZ ℓ)
shiftK (kL y) = kL (y ↥ₗ)

classify : Gen n → Kind n
classify (gate₀ (ω-gate ()))
classify (gate₁ (X-gate ()))
classify (gate₁ T-gate)    = kT e₀
classify (gate₂ CNOT-gate) = kL cnot
classify (gate₂ SWAP-gate) = kL swap
classify (g ↥)             = shiftK (classify g)

⟦_⟧ₖ : Kind n → Circuit n
⟦ kT ℓ ⟧ₖ = Pz ℓ
⟦ kL y ⟧ₖ = [ ι y ]ʷ

private
  shift-sound : (k : Kind n) → (₁₊ n) ⊢ ⟦ k ⟧ₖ ↑ ≈ ⟦ shiftK k ⟧ₖ
  shift-sound (kT ℓ) = Pz-↑ ℓ
  shift-sound {n} (kL y) = Width.refl

classify-sound : (g : Gen n) → n ⊢ [ g ]ʷ ≈ ⟦ classify g ⟧ₖ
classify-sound (gate₀ (ω-gate ()))
classify-sound (gate₁ (X-gate ()))
classify-sound {suc n} (gate₁ T-gate) = by-assoc Eq.refl
  where open Width (₁₊ n)
classify-sound (gate₂ CNOT-gate) = Width.refl
classify-sound (gate₂ SWAP-gate) = Width.refl
classify-sound (g ↥) = Width.trans (lift (classify-sound g)) (shift-sound (classify g))

record Dec (n : ℕ) : Set where
  constructor dec
  field
    pe : PE n
    linear : Word (LGen n)

⌜_⌝ᵈ : Dec n → Circuit n
⌜ dec pe L ⌝ᵈ = prod pe • ⌊ L ⌋

step : Dec n → Kind n → Dec n
step (dec pe L) (kL y) = dec pe (L • [ y ]ʷ)
step {suc n} (dec pe L) (kT s) = dec (pe ++ (rowT s L , 1) ∷ []) L

step-sound : (D : Dec n) (k : Kind n) → n ⊢ ⌜ D ⌝ᵈ • ⟦ k ⟧ₖ ≈ ⌜ step D k ⌝ᵈ
step-sound (dec pe L) (kL y) = Width.assoc
step-sound {suc n} (dec pe L) (kT s) = trans assoc
  (trans (back _ (L-conj s L)) (trans (sym assoc)
    (front _ (sym (trans (prod-++ pe ((rowT s L , 1) ∷ [])) (back _ right-unit))))))
  where open Width (suc n)

run-dec : Dec n → Circuit n → Dec n
run-dec D [ g ]ʷ  = step D (classify g)
run-dec D ε       = D
run-dec D (w • v) = run-dec (run-dec D w) v

run-dec-sound : (D : Dec n) (w : Circuit n) → n ⊢ ⌜ D ⌝ᵈ • w ≈ ⌜ run-dec D w ⌝ᵈ
run-dec-sound {n} D [ g ]ʷ = trans (back _ (classify-sound g)) (step-sound D (classify g))
  where open Width n
run-dec-sound {n} D ε = right-unit
  where open Width n
run-dec-sound {n} D (w • v) =
  trans (sym assoc) (trans (front _ (run-dec-sound D w)) (run-dec-sound (run-dec D w) v))
  where open Width n

emptyDec : Dec n
emptyDec = dec [] ε

decompose : (w : Circuit n) → n ⊢ w ≈ ⌜ run-dec emptyDec w ⌝ᵈ
decompose {n} w = begin
  w                        ≈⟨ sym left-unit ⟩
  ε • w                    ≈⟨ front _ (sym emptyDec-ε) ⟩
  ⌜ emptyDec ⌝ᵈ • w              ≈⟨ run-dec-sound emptyDec w ⟩
  ⌜ run-dec emptyDec w ⌝ᵈ        ∎
  where
  open Width n
  emptyDec-ε : n ⊢ ⌜ emptyDec {n} ⌝ᵈ ≈ ε
  emptyDec-ε = left-unit

-- Phase-free action determines the entire linear factor. After its
-- cancellation, the mask induction compares the diagonal factors.
shape : (pe : PE n) (L : Word (LGen n)) (x : Bits n) →
        fn ⌜ dec pe L ⌝ᵈ x ≡ lmapʷ L x
shape pe L x rewrite PS-⌊⌋ L x = Eq.cong proj₁ (read-prod pe (lmapʷ L x))

cmp : Complete m → (D D′ : Dec (₁₊ m)) → ⟦ ⌜ D ⌝ᵈ ⟧ ≐ ⟦ ⌜ D′ ⌝ᵈ ⟧ →
      (₁₊ m) ⊢ ⌜ D ⌝ᵈ ≈ ⌜ D′ ⌝ᵈ
cmp {m} IH (dec pe L) (dec qe K) p = cong DD LL
  where
  open Width (₁₊ m)
  eq : ⟦ ⌊ L ⌋ ⟧ ≐ ⟦ ⌊ K ⌋ ⟧
  eq x = Eq.trans (PS-⌊⌋ L x) (Eq.trans (Eq.cong (_, 𝟘)
           (Eq.trans (Eq.sym (shape pe L x)) (Eq.trans (Eq.cong proj₁ (p x)) (shape qe K x))))
           (Eq.sym (PS-⌊⌋ K x)))
  LL : ⌊ L ⌋ ≈ ⌊ K ⌋
  LL = linear-complete IH L K eq
  DD : prod pe ≈ prod qe
  DD = diagonal-complete pe qe (cancelʳ-⟦⟧ (prod pe) (prod qe) ⌊ K ⌋
        (≐-trans (sound (back (prod pe) (sym LL))) p))

complete₀ : Complete 0
complete₀ {w} {v} _ = Width.trans (unit w) (Width.sym (unit v))
  where
  unit : (u : Circuit 0) → 0 ⊢ u ≈ ε
  unit [ gate₀ (ω-gate ()) ]ʷ
  unit ε = Width.refl
  unit (a • b) = Width.trans (Width.cong (unit a) (unit b)) Width.left-unit

complete-step : Complete m → Complete (₁₊ m)
complete-step {m} IH {w} {v} e =
  trans (decompose w)
    (trans (cmp IH (run-dec emptyDec w) (run-dec emptyDec v)
              (≐-trans (sound (sym (decompose w))) (≐-trans e (sound (decompose v)))))
           (sym (decompose v)))
  where open Width (₁₊ m)

completeness : (n : ℕ) → Complete n
completeness zero    = complete₀
completeness (suc m) = complete-step (completeness m)

-- The theorem: circuits with the same operator are equal.
complete : ∀ {n} {w v : Circuit n} → ⟦ w ⟧ ≐ ⟦ v ⟧ → n ⊢ w ≈ v
complete {n} = completeness n
