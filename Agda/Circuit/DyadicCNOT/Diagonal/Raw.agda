{-# OPTIONS --safe --cubical-compatible #-}
open import Data.Bool.Base using (Bool ; false ; true ; _xor_)
open import Data.Nat.Base using (ℕ)
module Circuit.DyadicCNOT.Diagonal.Raw (κ₀ : ℕ) (aff : Bool) where

open import Data.Product.Base using (_,_ ; proj₁ ; proj₂)
open import Data.Vec.Base using (_∷_)
open import Data.Bool.Properties using (xor-assoc ; xor-comm)
open import Data.Nat.Base using (zero ; suc ; _*_ ; _∸_ ; _≤_ ; pred) renaming (_+_ to _⊞_)
import Data.Nat.Properties as N
open import Data.Nat.DivMod using (m*n%n≡0)
open import Data.Fin.Properties using (toℕ-injective)
open import Relation.Binary.PropositionalEquality using (_≡_ ; refl ; cong ; cong₂ ; trans ; sym)
open import Word.Base using (Word ; wmap ; [_]ʷ ; ε ; _•_ ; _^_)
open import Circuit.DyadicCNOT.Semantics κ₀
open import Circuit.DyadicCNOT.Syntactics κ₀ aff
open import Circuit.DyadicCNOT.Interpretation κ₀ aff
open import Circuit.DyadicCNOT.Count κ₀ aff
open import Circuit.DyadicCNOT.Layers κ₀ aff using (module Arrange)
open import Circuit.DyadicCNOT.Linear.Base κ₀ aff using (NZ ; e₀ ; sw ; cx ; LGen ; _↥ₗ ; ⌊_⌋)
open import Circuit.DyadicCNOT.Linear.Semantics κ₀ aff using (dot)
private variable n m : ℕ

At : Bits n → Circuit n → ℕ → Set
At x w e = ⟦ w ⟧ x ≡ (x , res e)

follow : {a b : Circuit n} {x y z : Bits n} {i j : Residue} →
         ⟦ a ⟧ y ≡ (z , i) → ⟦ b ⟧ x ≡ (y , j) → ⟦ a • b ⟧ x ≡ (z , j + i)
follow {a = a} {j = j} p q = trans (cong (λ u →
    proj₁ (⟦ a ⟧ (proj₁ u)) , proj₂ u + proj₂ (⟦ a ⟧ (proj₁ u))) q)
    (cong (λ u → proj₁ u , j + proj₂ u) p)

combine : ∀ {x : Bits n} {a b : Circuit n} {i j} → At x a i → At x b j → At x (a • b) (i ⊞ j)
combine {x = x} {a} {b} {i} {j} p q =
  trans (follow {a = a} {b} p q) (cong (x ,_) (trans (+-comm (res j) (res i)) (sym (sum i j))))

powAt : ∀ {x : Bits n} {a : Circuit n} {i} → At x a i → ∀ k → At x (a ^ k) (k * i)
powAt p zero = refl
powAt {x = x} {a} {i} p (suc zero) = trans p (cong (λ v → x , res v) (sym (N.+-identityʳ i)))
powAt {x = x} {a} {i} p (suc (suc k)) =
  combine {a = a} {a ^ suc k} {i} {suc k * i} p (powAt {a = a} {i} p (suc k))

-- Shifting a linear word commutes with its embedding. Keep this
-- semantic proof independent of the syntactic inverse construction.
private
  embed-up : (w : Word (LGen n)) → ⌊ wmap _↥ₗ w ⌋ ≡ ⌊ w ⌋ ↑
  embed-up [ g ]ʷ = refl
  embed-up ε = refl
  embed-up (u • v) = cong₂ _•_ (embed-up u) (embed-up v)

-- Figure 1. The target acquires the XOR of all selected controls.
-- The two routing swaps restore the position and value of each control.
forward : (s : NZ n) (a : Bool) (x : Bits n) →
          ⟦ ⌊ fan s ⌋ ⟧ (a ∷ x) ≡ ((dot s x xor a) ∷ x , 𝟘)
forward e₀ a (b ∷ x) = refl
forward (sw s) a (b ∷ x) rewrite embed-up (fan s)
  | up-word ⌊ fan s ⌋ (b ∷ a ∷ x) | forward s a x = refl
forward (cx s) a (b ∷ x) rewrite embed-up (fan s)
  | up-word ⌊ fan s ⌋ (b ∷ a ∷ x) | forward s a x
  | xor-comm (dot s x) b | xor-assoc b (dot s x) a = refl

reverseUp : (w : Circuit n) → rev (w ↑) ≡ rev w ↑
reverseUp Word.Base.[ x ]ʷ = refl
reverseUp ε = refl
reverseUp (a • b) = cong₂ _•_ (reverseUp b) (reverseUp a)

xor-inv : ∀ a b → b xor (b xor a) ≡ a
xor-inv false false = refl
xor-inv true false = refl
xor-inv true true = refl
xor-inv false true = refl

-- Reverse the literal fan after computing the parity.
backward : (s : NZ n) (a : Bool) (x : Bits n) →
           ⟦ rev ⌊ fan s ⌋ ⟧ ((dot s x xor a) ∷ x) ≡ (a ∷ x , 𝟘)
backward e₀ a (b ∷ x) rewrite xor-inv a b = refl
backward (sw s) a (b ∷ x) rewrite embed-up (fan s) | reverseUp ⌊ fan s ⌋
  | up-word (rev ⌊ fan s ⌋) (b ∷ (dot s x xor a) ∷ x) | backward s a x = refl
backward (cx s) a (b ∷ x) rewrite embed-up (fan s) | reverseUp ⌊ fan s ⌋
  | xor-comm (dot s x) b | xor-assoc b (dot s x) a | xor-inv (dot s x xor a) b
  | up-word (rev ⌊ fan s ⌋) (b ∷ (dot s x xor a) ∷ x) | backward s a x = refl

t-at : ∀ a (x : Bits n) → At (a ∷ x) T (digit a)
t-at true x = refl
t-at false x = refl

parityAt : (s : NZ n) (x : Bits n) → At x (parity s) (odd x s)
parityAt e₀ (a ∷ x) = t-at a x
parityAt (sw s) (a ∷ x) rewrite up-word (parity s) (a ∷ x) | parityAt s x = refl
parityAt (cx s) (a ∷ x) =
  trans (follow {a = rev ⌊ fan s ⌋} {T • ⌊ fan s ⌋}
    (backward s a x) (follow {a = T} {⌊ fan s ⌋} (t-at target x) (forward s a x)))
    (cong ((a ∷ x) ,_) (trans (+-identityʳ (𝟘 + e)) (+-identityˡ e)))
  where
  target = dot s x xor a
  e = res (digit target)

triple : (x : Bits m) (k : ℕ) (a b c : Circuit m) (i j l : ℕ) →
         At x a (k * i) → At x b (k * j) → At x c (k * l) → At x (a • b • c) (k * (i ⊞ (j ⊞ l)))
triple x k a b c i j l p q r rewrite N.*-distribˡ-+ k i (j ⊞ l) | N.*-distribˡ-+ k j l =
  combine {a = a} {b • c} {k * i} {(k * j) ⊞ k * l} p
    (combine {a = b} {c} {k * j} {k * l} q r)

cubeAt : (s : NZ n) (x : Bits m) (f : NZ n → Circuit m)
                  (g : NZ n → ℕ) (k : ℕ) → (∀ t → At x (f t) (k * g t)) →
                  At x (cube s f) (k * allSum s g)
cubeAt e₀ x f g k h = h e₀
cubeAt (sw s) x f g k h = cubeAt s x (λ t → f (sw t)) (λ t → g (sw t)) k (λ t → h (sw t))
cubeAt (cx s) x f g k h = triple x k (f e₀) (cube s (λ t → f (sw t))) (cube s (λ t → f (cx t))) (g e₀) (allSum s (λ t → g (sw t))) (allSum s (λ t → g (cx t)))
  (h e₀) (cubeAt s x (λ t → f (sw t)) (λ t → g (sw t)) k (λ t → h (sw t)))
         (cubeAt s x (λ t → f (cx t)) (λ t → g (cx t)) k (λ t → h (cx t)))

properAt : (s : NZ n) (x : Bits m) (f : NZ n → Circuit m)
                  (g : NZ n → ℕ) (k : ℕ) → (∀ t → At x (f t) (k * g t)) →
                  At x (proper s f) (k * omitted s g)
properAt e₀ x f g k h rewrite N.*-zeroʳ k = refl
properAt (sw s) x f g k h = properAt s x (λ t → f (sw t)) (λ t → g (sw t)) k (λ t → h (sw t))
properAt (cx s) x f g k h = triple x k (f e₀) (cube s (λ t → f (sw t))) (proper s (λ t → f (cx t))) (g e₀) (allSum s (λ t → g (sw t))) (omitted s (λ t → g (cx t)))
  (h e₀) (cubeAt s x (λ t → f (sw t)) (λ t → g (sw t)) k (λ t → h (sw t)))
         (properAt s x (λ t → f (cx t)) (λ t → g (cx t)) k (λ t → h (cx t)))

wrapN : ∀ i → res (M * i) ≡ 𝟘
wrapN i = trans (cong res (N.*-comm M i)) (toℕ-injective (trans (val (i * M)) (m*n%n≡0 i M)))

total : (s : NZ n) → weight s ≤ suc level → (x : Bits n) →
         res (bound (weight s) * allSum s (odd x)) ≡ 𝟘
total s hi x rewrite count s x with some s x
... | false = cong res (N.*-zeroʳ (bound (weight s)))
... | true = trans (cong res (capacity (weight s) (nonempty s) hi)) wrap

convert : ∀ d i j → d ≤ M → res (d * (i ⊞ j)) ≡ 𝟘 → res (d * j) ≡ res ((M ∸ d) * i)
convert d i j le e = +-cancelˡ (res (d * i)) _ _
  (trans (sym (sum (d * i) (d * j)))
  (trans (cong res (sym (N.*-distribˡ-+ d i j)))
  (trans e (sym (trans (sym (sum (d * i) ((M ∸ d) * i)))
  (trans (cong res (sym (N.*-distribʳ-+ i d (M ∸ d))))
  (trans (cong (λ l → res (l * i)) (trans (N.+-comm d (M ∸ d)) (N.m∸n+n≡m le))) (wrapN i))))))))

-- A change of order contributes the same phase since the atoms
-- preserve the input bits. Apply this to the prescribed layer order.
private
  commute : (q : ℕ) (u v : NZ n) →
    ⟦ parity u ^ q • parity v ^ q ⟧ ≐ ⟦ parity v ^ q • parity u ^ q ⟧
  commute q u v x =
    trans (follow {a = parity u ^ q} {parity v ^ q} pu pv)
      (trans (cong (x ,_) (+-comm (res (q * odd x v)) (res (q * odd x u))))
             (sym (follow {a = parity v ^ q} {parity u ^ q} pv pu)))
    where
    pu = powAt {a = parity u} {odd x u} (parityAt u x) q
    pv = powAt {a = parity v} {odd x v} (parityAt v x) q

  layerAt : (s : NZ n) (x : Bits n) (q : ℕ) →
            At x (layers s (λ t → parity t ^ q)) (q * omitted s (odd x))
  layerAt {n} s x q = trans (reorder s x)
    (properAt s x (λ t → parity t ^ q) (odd x) q
      (λ t → powAt {a = parity t} {odd x t} (parityAt t x) q))
    where
    open Arrange n (λ t → parity t ^ q) (λ a b → ⟦ a ⟧ ≐ ⟦ b ⟧)
      (λ {a} → ≐-refl ⟦ a ⟧) ≐-sym ≐-trans ⊙-cong
      (λ {a b c} → ⊙-assoc ⟦ a ⟧ ⟦ b ⟧ ⟦ c ⟧)
      (λ {a} → ⊙-identityˡ ⟦ a ⟧) (λ {a} → ⊙-identityʳ ⟦ a ⟧)
      (commute q) using (reorder)

validF : (s : NZ n) → weight s ≤ suc level → (x : Bits n) →
  ⟦ parity s ^ bound (weight s) ⟧ x ≡
  ⟦ layers s (λ t → parity t ^ (M ∸ bound (weight s))) ⟧ x
validF s hi x = trans (powAt {a = parity s} {odd x s} (parityAt s x) d)
  (trans (cong (x ,_) (convert d (omitted s (odd x)) (odd x s) (bounded (weight s) (nonempty s))
     (trans (cong (λ i → res (d * i)) (sym (partition s (odd x)))) (total s hi x))))
   (sym (layerAt s x q)))
  where
  d = bound (weight s)
  q = M ∸ d
