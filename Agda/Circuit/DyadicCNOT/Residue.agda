{-# OPTIONS --safe --cubical-compatible #-}
open import Data.Nat.Base using (ℕ)
module Circuit.DyadicCNOT.Residue (κ₀ : ℕ) where
open import Circuit.DyadicCNOT.Precision κ₀
open import Data.Fin using (Fin ; toℕ)
open import Data.Fin.Properties using (toℕ-injective ; toℕ-fromℕ< ; toℕ<n ; _≟_)
open import Data.Nat.Base using (_%_ ; _∸_) renaming (_+_ to _⊞_)
open import Data.Nat.DivMod using (_mod_ ; m%n<n ; m<n⇒m%n≡m ; %-distribˡ-+ ; [m+n]%n≡m%n)
import Data.Nat.Properties as N
open import Relation.Binary.Definitions using (DecidableEquality)
import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_ ; trans ; sym ; cong ; cong₂ ; refl)

Residue = Fin M
_≟ᵣ_ : DecidableEquality Residue
_≟ᵣ_ = _≟_

res : ℕ → Residue
res a = a mod M

𝟘 𝟙 : Residue
𝟘 = res 0
𝟙 = res 1

infixl 6 _+_
_+_ : Residue → Residue → Residue
a + b = res (toℕ a ⊞ toℕ b)

val : ∀ a → toℕ (res a) ≡ a % M
val a = toℕ-fromℕ< (m%n<n a M)

repr : ∀ a → res (toℕ a) ≡ a
repr a = toℕ-injective (trans (val (toℕ a)) (m<n⇒m%n≡m (toℕ<n a)))

sum : ∀ a b → res (a ⊞ b) ≡ res a + res b
sum a b = toℕ-injective (trans (val (a ⊞ b)) (trans (%-distribˡ-+ a b M)
  (trans (cong (_% M) (cong₂ _⊞_ (sym (val a)) (sym (val b)))) (sym (val (toℕ (res a) ⊞ toℕ (res b)))))))

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc a b c = trans (cong ((a + b) +_) (sym (repr c)))
  (trans (sym (sum (toℕ a ⊞ toℕ b) (toℕ c)))
  (trans (cong res (N.+-assoc (toℕ a) (toℕ b) (toℕ c)))
  (trans (sum (toℕ a) _) (cong (_+ (b + c)) (repr a)))))

+-comm : ∀ a b → a + b ≡ b + a
+-comm a b = cong res (N.+-comm (toℕ a) (toℕ b))

+-identityˡ : ∀ a → 𝟘 + a ≡ a
+-identityˡ a = repr a

+-identityʳ : ∀ a → a + 𝟘 ≡ a
+-identityʳ a = trans (+-comm a 𝟘) (+-identityˡ a)

wrap : res M ≡ 𝟘
wrap = toℕ-injective (trans (val M) (trans ([m+n]%n≡m%n 0 M) (sym (val 0))))

neg : Residue → Residue
neg a = res (M ∸ toℕ a)

inv : ∀ a → neg a + a ≡ 𝟘
inv a = trans (cong (neg a +_) (sym (repr a))) (trans (sym (sum (M ∸ toℕ a) (toℕ a)))
        (trans (cong res (N.m∸n+n≡m (N.<⇒≤ (toℕ<n a)))) wrap))

+-cancelˡ : ∀ a b c → a + b ≡ a + c → b ≡ c
+-cancelˡ a b c e = trans (sym (undo b)) (trans (cong (neg a +_) e) (undo c))
  where
  undo : ∀ x → neg a + (a + x) ≡ x
  undo x = trans (sym (+-assoc (neg a) a x)) (trans (cong (_+ x) (inv a)) (+-identityˡ x))
