{-# OPTIONS --safe --cubical-compatible #-}

-- Rectangular binary-register matrices over an arbitrary commutative
-- semiring. The first index is the input, the second is the output.
-- A matrix is not assumed to be unitary or trace preserving.
open import Algebra.Bundles using (CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Semantics.Matrices (S : CommutativeSemiring 0ℓ 0ℓ) where

open CommutativeSemiring S
import Algebra.Properties.CommutativeSemigroup as AC
open import Data.Bool.Base using (Bool ; true ; false)
open import Data.Nat.Base using (ℕ ; suc) renaming (_+_ to _+ℕ_)
open import Data.Vec.Base using (Vec ; [] ; _∷_ ; take ; drop)
open import Circuit.Semantics.Model using (Model)

private variable
  i j k l m n p q : ℕ

B : ℕ → Set
B = Vec Bool

Mat : ℕ → ℕ → Set
Mat m n = B m → B n → Carrier

sum : ∀ n → (B n → Carrier) → Carrier
sum 0 f = f []
sum (suc n) f = sum n (λ x → f (false ∷ x)) + sum n (λ x → f (true ∷ x))

congΣ : (n : ℕ) {f g : B n → Carrier} → (∀ x → f x ≈ g x) → sum n f ≈ sum n g
congΣ 0 eq = eq []
congΣ (suc n) eq = +-cong (congΣ n (λ x → eq (false ∷ x))) (congΣ n (λ x → eq (true ∷ x)))

zeroΣ : ∀ n → sum n (λ _ → 0#) ≈ 0#
zeroΣ 0 = refl
zeroΣ (suc n) = trans (+-cong (zeroΣ n) (zeroΣ n)) (+-identityˡ _)

addΣ : ∀ n (f g : B n → Carrier) → sum n (λ x → f x + g x) ≈ sum n f + sum n g
addΣ 0 f g = refl
addΣ (suc n) f g = trans
  (+-cong (addΣ n (λ x → f (false ∷ x)) (λ x → g (false ∷ x)))
          (addΣ n (λ x → f (true ∷ x)) (λ x → g (true ∷ x))))
  (AC.medial +-commutativeSemigroup _ _ _ _)

leftΣ : ∀ n a (f : B n → Carrier) → sum n (λ x → a * f x) ≈ a * sum n f
leftΣ 0 a f = refl
leftΣ (suc n) a f = trans
  (+-cong (leftΣ n a (λ x → f (false ∷ x))) (leftΣ n a (λ x → f (true ∷ x))))
  (sym (distribˡ a _ _))

rightΣ : ∀ n (f : B n → Carrier) a → sum n (λ x → f x * a) ≈ sum n f * a
rightΣ n f a = trans (congΣ n (λ x → *-comm (f x) a))
                     (trans (leftΣ n a f) (*-comm a _))

swapΣ : ∀ m n (f : B m → B n → Carrier)
      → sum m (λ x → sum n (f x)) ≈ sum n (λ y → sum m (λ x → f x y))
swapΣ 0 n f = refl
swapΣ (suc m) n f = trans
  (+-cong (swapΣ m n (λ x → f (false ∷ x))) (swapΣ m n (λ x → f (true ∷ x))))
  (sym (addΣ n (λ y → sum m (λ x → f (false ∷ x) y)) (λ y → sum m (λ x → f (true ∷ x) y))))

productΣ : ∀ m n (f : B m → Carrier) (g : B n → Carrier)
         → sum (m +ℕ n) (λ x → f (take m x) * g (drop m x)) ≈ sum m f * sum n g
productΣ 0 n f g = leftΣ n (f []) g
productΣ (suc m) n f g = trans
  (+-cong (productΣ m n (λ x → f (false ∷ x)) g) (productΣ m n (λ x → f (true ∷ x)) g))
  (sym (distribʳ _ _ _))

δ : Mat n n
δ [] [] = 1#
δ (false ∷ x) (false ∷ y) = δ x y
δ (true ∷ x) (true ∷ y) = δ x y
δ (false ∷ x) (true ∷ y) = 0#
δ (true ∷ x) (false ∷ y) = 0#

δ-sym : (x y : B n) → δ x y ≈ δ y x
δ-sym [] [] = refl
δ-sym (false ∷ x) (false ∷ y) = δ-sym x y
δ-sym (true ∷ x) (true ∷ y) = δ-sym x y
δ-sym (false ∷ x) (true ∷ y) = refl
δ-sym (true ∷ x) (false ∷ y) = refl

select : (x : B n) (f : B n → Carrier) → sum n (λ y → δ x y * f y) ≈ f x
select [] f = *-identityˡ _
select {suc n} (false ∷ x) f = trans
  (+-cong (select x (λ y → f (false ∷ y)))
          (trans (congΣ n (λ y → zeroˡ (f (true ∷ y)))) (zeroΣ n))) (+-identityʳ _)
select {suc n} (true ∷ x) f = trans
  (+-cong (trans (congΣ n (λ y → zeroˡ (f (false ∷ y)))) (zeroΣ n))
          (select x (λ y → f (true ∷ y)))) (+-identityˡ _)

split : ∀ m n (x y : B (m +ℕ n))
      → δ (take m x) (take m y) * δ (drop m x) (drop m y) ≈ δ x y
split 0 n x y = *-identityˡ _
split (suc m) n (false ∷ x) (false ∷ y) = split m n x y
split (suc m) n (true ∷ x) (true ∷ y) = split m n x y
split (suc m) n (false ∷ x) (true ∷ y) = zeroˡ _
split (suc m) n (true ∷ x) (false ∷ y) = zeroˡ _

infix 4 _∼_
infixr 6 _≫_
infixr 7 _⊠_
_∼_ : Mat m n → Mat m n → Set
f ∼ g = ∀ x y → f x y ≈ g x y

_≫_ : Mat m n → Mat n p → Mat m p
_≫_ {n = n} f g x z = sum n (λ y → f x y * g y z)

_⊠_ : Mat m n → Mat p q → Mat (m +ℕ p) (n +ℕ q)
_⊠_ {m} {n} f g x y = f (take m x) (take n y) * g (drop m x) (drop n y)

associate : (f : Mat i j) (g : Mat j k) (h : Mat k l)
          → (f ≫ g) ≫ h ∼ f ≫ g ≫ h
associate {j = j} {k} f g h x y =
  trans (congΣ k λ z → sym (rightΣ j (λ w → f x w * g w z) (h z y)))
  (trans (swapΣ k j λ z w → (f x w * g w z) * h z y)
  (congΣ j λ w → trans (congΣ k λ z → *-assoc (f x w) (g w z) (h z y))
                        (leftΣ k (f x w) (λ z → g w z * h z y))))

exchange : (f : Mat i j) (g : Mat j k) (h : Mat m n) (t : Mat n p)
         → (f ≫ g) ⊠ (h ≫ t) ∼ (f ⊠ h) ≫ (g ⊠ t)
exchange {i} {j} {k} {m} {n} f g h t x y = sym (trans
  (congΣ (j +ℕ n) (λ z → AC.medial *-commutativeSemigroup
    (f (take i x) (take j z)) (h (drop i x) (drop j z))
    (g (take j z) (take k y)) (t (drop j z) (drop k y))))
  (productΣ j n (λ u → f (take i x) u * g u (take k y))
                (λ v → h (drop i x) v * t v (drop k y))))

model : Model
model = record
  { Hom = Mat
  ; _≈_ = _∼_
  ; unit = δ
  ; _∙_ = _≫_
  ; _⊕_ = _⊠_
  ; refl = λ x y → refl
  ; sym = λ e x y → sym (e x y)
  ; trans = λ e e′ x y → trans (e x y) (e′ x y)
  ; seq = λ {n = n} e e′ x y → congΣ n (λ z → *-cong (e x z) (e′ z y))
  ; par = λ {m = m} {n} e e′ x y → *-cong (e (take m x) (take n y)) (e′ (drop m x) (drop n y))
  ; assoc = λ {f = f} {g} {h} → associate f g h
  ; left-unit = λ {f = f} x y → select x (λ z → f z y)
  ; right-unit = λ {n = n} {f = f} x y → trans
      (congΣ n (λ z → trans (*-comm (f x z) (δ z y)) (*-cong (δ-sym z y) refl))) (select y (f x))
  ; tensor-id = λ {m} {n} → split m n
  ; interchange = λ {f = f} {g} {h} {t} → exchange f g h t
  }
