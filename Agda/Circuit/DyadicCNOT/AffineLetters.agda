{-# OPTIONS --safe --cubical-compatible #-}
open import Data.Bool.Base using (true)
open import Data.Nat.Base using (ℕ)
module Circuit.DyadicCNOT.AffineLetters (κ₀ : ℕ) where

open import Data.Unit.Base public using (tt)
open import Data.Nat.Base using (_%_)
open import Word.Base using (ε ; _•_ ; _^_)
open import Notations using (₁₊ ; ₂₊)
import Circuit.Prop
import Relation.Binary.PropositionalEquality as E
open import Circuit.DyadicCNOT.Syntactics κ₀ true public
  renaming (ω-gate to ω-raw ; X-gate to X-raw ; X-gen to X-letter ; ω-gen to ω-letter)
open import Circuit.DyadicCNOT.Reasoning κ₀ true
open import Circuit.DyadicCNOT.Inverse κ₀ true using (module Inv)
open import Circuit.DyadicCNOT.Powers κ₀ true
open import Circuit.DyadicCNOT.Units κ₀ true
private variable n : ℕ

pattern ω-gate = ω-raw tt
pattern X-gate = X-raw tt
pattern X-gen = gate₁ X-gate

ω : Circuit n
ω = scalar tt

X : Circuit (₁₊ n)
X = flip-bit tt

private module LP = Circuit.Prop.Lift-To-Prop Gate SWAP-gate _SRel,_===_
open LP.Single-Scalar (λ { ω-gate ω-gate → E.refl }) public using (comm-gate₀-w)

swap-X : (₂₊ n) ⊢ X • SWAP ≈ SWAP • X ↑
swap-X = sym-rule (σ-nat₁ X-gate)

-- Commutation with the target is derived from BX by conjugating twice.
target : (₂₊ n) ⊢ CNOT • X • CNOT ≈ X
target {n} = Inv.•-cancelˡ (₂₊ n) {g = X ↑ • X} (begin
  (X ↑ • X) • CNOT • X • CNOT
    ≈⟨ front _ (sym (ax (BX tt))) ⟩
  (CNOT • X ↑ • CNOT) • CNOT • X • CNOT
    ≈⟨ by-passoc ((□ • □ • □) • □ • □ • □) (□ • □ • (□ • □) • □ • □) E.refl ⟩
  CNOT • X ↑ • (CNOT • CNOT) • X • CNOT
    ≈⟨ back _ (back _ (trans (front _ c²) left-unit)) ⟩
  CNOT • X ↑ • X • CNOT
    ≈⟨ back _ (sym assoc) ⟩
  CNOT • (X ↑ • X) • CNOT
    ≈⟨ back _ (front _ (sym (ax (BX tt)))) ⟩
  CNOT • (CNOT • X ↑ • CNOT) • CNOT
    ≈⟨ by-passoc (□ • (□ • □ • □) • □) ((□ • □) • □ • (□ • □)) E.refl ⟩
  (CNOT • CNOT) • X ↑ • (CNOT • CNOT)
    ≈⟨ trans (cong c² (back _ c²)) (trans left-unit right-unit) ⟩
  X ↑
    ≈⟨ sym (trans assoc (trans (back _ (ax (DX tt))) right-unit)) ⟩
  (X ↑ • X) • X ∎)
  where open Width (₂₊ n)

reflected : (₁₊ n) ⊢ X • T • X ≈ ω • T ^ predecessor
reflected {n} = trans (sym right-unit)
  (trans (back _ (sym (trans (sym (Pow.pow-suc (₁₊ n) T predecessor)) (ax F₁))))
  (trans (by-passoc ((□ • □ • □) • □ • □) ((□ • □ • □ • □) • □) E.refl)
         (front _ (ax (DXR tt)))))
  where open Width (₁₊ n)

ω-comm : (w : Circuit n) → n ⊢ ω • w ≈ w • ω
ω-comm w = Width.sym (comm-gate₀-w ω-gate w)

ωᵏ-comm : (k : ℕ) (w : Circuit n) → n ⊢ ω ^ k • w ≈ w • ω ^ k
ωᵏ-comm {n} k w = Pow.pow-comm n k (ω-comm w)

ω↑ : (₁₊ n) ⊢ ω ↑ ≈ ω
ω↑ = ax' (ω↑=ω ω-gate)

ωᵏ-mod : (k : ℕ) → n ⊢ ω ^ k ≈ ω ^ (k % M)
ωᵏ-mod {n} k = Pow.pow-mod-by n ω M (ax (D₀ tt)) k
