{-# OPTIONS --safe --cubical-compatible #-}
open import Data.Bool.Base using (Bool)
open import Data.Nat.Base using (ℕ)
module Typed.Makary.Units (κ₀ : ℕ) (aff : Bool) where

open import Data.Nat.Base using (suc ; s≤s ; z≤n)
open import Data.Nat.Properties using (m+n∸m≡n ; +-comm)
open import Data.Product.Base using (_,_)
open import Word.Base using ([_]ʷ ; ε ; _•_ ; _^_)
open import Notations using (₁₊ ; ₂₊ ; ₃₊)
open import Typed.Makary.Syntactics κ₀ aff
open import Typed.Makary.Reasoning κ₀ aff
open import Typed.Makary.Linear.Base κ₀ aff using (e₀ ; cx)
open import Typed.Makary.Arithmetic κ₀ aff
open import Presentation.GroupLike using (Grouplike)
import Relation.Binary.PropositionalEquality as E
private variable n : ℕ

-- Appendix A. No formal inverses or CNOT cancellation laws are assumed.
module Binary (n : ℕ) where
  open Width (₂₊ n)
  open Law (₂₊ n)
  f₂ : U ^ half ≈ T ^ half • (T ↑) ^ half
  f₂ = trans (pow-cong half (sym (trans left-unit right-unit)))
     (trans (ax (Fᵣ (cx e₀) (s≤s (s≤s z≤n)) (s≤s (s≤s z≤n))))
     (trans (back _ right-unit)
            (refl' (E.cong (λ d → T ^ d • (T ↑) ^ d) (m+n∸m≡n half half)))))

  rotate : T ^ half • T ^ half ≈ ε
  rotate = trans (sym (pow-+ T half half)) (ax F₁)
  rotate′ : (T ↑) ^ half • (T ↑) ^ half ≈ ε
  rotate′ = trans (sym (pow-+ (T ↑) half half))
                  (trans (refl' (E.sym (↑-pow T M))) (lift (ax F₁)))

  tail : Circuit (₂₊ n)
  tail = (T • CNOT) • (U ^ pred₂ (suc κ₀)) • ((T ↑) ^ half • T ^ half)
  right : CNOT • tail ≈ ε
  right = trans (sym assoc)
           (trans (sym assoc)
           (trans (front _ (trans (sym (pow-suc U (pred₂ (suc κ₀)))) f₂))
           (trans assoc (trans (back _ (Involution.cancelˡ rotate′ _)) rotate))))

  -- Cancel the reversed CNOT on the right, using the right inverse above.
  reverse : CX01 • (SWAP • tail • SWAP) ≈ ε
  reverse = trans (by-passoc ((□ • □ • □) • □ • □ • □) (□ • □ • (□ • □) • □ • □) E.refl)
            (trans (back _ (back _ (front _ swap-order)))
            (trans (back _ (back _ left-unit))
            (trans (back _ (sym assoc))
            (trans (back _ (front _ right)) (trans (back _ left-unit) swap-order)))))

  cancel : ∀ {a b} → a • CX01 ≈ b • CX01 → a ≈ b
  cancel {a} {b} p = trans (sym (undo a)) (trans (front _ p) (undo b))
    where
    undo : ∀ x → (x • CX01) • (SWAP • tail • SWAP) ≈ x
    undo x = trans assoc (trans (back _ reverse) right-unit)

  c²′ : CNOT • CNOT ≈ ε
  c²′ = cancel (trans assoc
     (trans (back _ (ax B₁))
     (trans (sym (Involution.cancelʳ swap-order _))
     (trans (sym assoc)
     (trans (front _ (trans assoc (trans (back _ assoc) (ax B₁))))
            (trans assoc (sym left-unit)))))))

c² : (₂₊ n) ⊢ CNOT • CNOT ≈ ε
c² {n} = Binary.c²′ n

three-CX : (₂₊ n) ⊢ SWAP ≈ CNOT • SWAP • CNOT • SWAP • CNOT
three-CX {n} = sym (trans (by-assoc E.refl)
  (trans (front _ (ax B₁)) (trans assoc (Involution.cancelʳ c² SWAP))))
  where open Width (₂₊ n)

control-phase : (₂₊ n) ⊢ CNOT • T ↑ • CNOT ≈ T ↑
control-phase {n} = Involution.conj← c² (ax B₂)
  where open Width (₂₊ n)

classical : (₃₊ n) ⊢ CNOT₂₀ ≈ CNOT • CNOT ↑ • CNOT • CNOT ↑
classical {n} = sym (trans (sym assoc)
    (trans (front _ exchange)
    (trans assoc (trans (back _ (trans assoc (trans (back _ (Involution.cancelˡ c² _)) (lift c²)))) right-unit))))
  where
  open Width (₃₊ n)
  outer : CNOT₂₀ • CNOT₂₀ ≈ ε
  outer = trans assoc (trans (back _ assoc)
          (trans (back _ (back _ (Involution.cancelˡ swap-order _)))
          (trans (back _ (Involution.cancelˡ (lift c²) _)) swap-order)))
  exchange : CNOT • CNOT ↑ ≈ CNOT₂₀ • CNOT ↑ • CNOT
  exchange = trans (sym (Involution.cancelˡ outer _)) (back _ (ax T₁))

private
  prev : (w : Circuit n) → n ⊢ w ^ M ≈ ε → n ⊢ w ^ predecessor • w ≈ ε
  prev {n} w q = trans (Pow.pow-comm predecessor refl) (trans (sym (Pow.pow-suc w predecessor)) q)
    where
    open Width n
    module Pow = Law n

grouplike : Grouplike (_VRel,_===_ n)
grouplike (ω-gen a) = scalar a ^ predecessor , prev (scalar a) (ax (D₀ a))
grouplike (X-gen a) = flip-bit a , ax (DX a)
grouplike T-gen = T ^ predecessor , prev T (ax F₁)
grouplike CNOT-gen = CNOT , c²
grouplike SWAP-gen = SWAP , swap-order
grouplike (g ↥) with grouplike g
... | ig , prf = ig ↑ , lemma-cong↑ (ig • [ g ]ʷ) ε prf
