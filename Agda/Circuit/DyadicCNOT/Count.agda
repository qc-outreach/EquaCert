{-# OPTIONS --safe --cubical-compatible #-}
open import Data.Bool.Base using (Bool ; true ; false ; _xor_)
open import Data.Nat.Base using (ℕ)
module Circuit.DyadicCNOT.Count (κ₀ : ℕ) (aff : Bool) where

open import Circuit.DyadicCNOT.Linear.Base κ₀ aff using (NZ ; e₀ ; sw ; cx)
open import Circuit.DyadicCNOT.Linear.Semantics κ₀ aff using (dot)
open import Circuit.DyadicCNOT.Semantics κ₀ using (Bits)
open import Circuit.DyadicCNOT.Syntactics κ₀ aff
open import Data.Vec.Base using (_∷_)
open import Data.Bool.Properties using (xor-identityʳ)
open import Data.Nat.Base using (suc ; zero ; _+_ ; _*_ ; _∸_ ; _≤_ ; s≤s ; z≤n ; pred)
open import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality using (_≡_ ; refl ; cong ; cong₂ ; trans ; sym ; subst ; subst₂)
private variable n : ℕ

digit : Bool → ℕ
digit false = 0
digit true = 1

allSum omitted : NZ n → (NZ n → ℕ) → ℕ
allSum e₀ f = f e₀
allSum (sw s) f = allSum s (λ t → f (sw t))
allSum (cx s) f = f e₀ + (allSum s (λ t → f (sw t)) + allSum s (λ t → f (cx t)))
omitted e₀ f = 0
omitted (sw s) f = omitted s (λ t → f (sw t))
omitted (cx s) f = f e₀ + (allSum s (λ t → f (sw t)) + omitted s (λ t → f (cx t)))

partition : (s : NZ n) (f : NZ n → ℕ) → allSum s f ≡ omitted s f + f s
partition e₀ f = refl
partition (sw s) f = partition s (λ t → f (sw t))
partition (cx s) f = trans (cong (λ x → f e₀ + (a + x)) (partition s (λ t → f (cx t))))
  (trans (cong (f e₀ +_) (sym (+-assoc a b c))) (sym (+-assoc (f e₀) (a + b) c)))
  where
  a = allSum s (λ t → f (sw t))
  b = omitted s (λ t → f (cx t))
  c = f (cx s)

sum-cong : (s : NZ n) (f g : NZ n → ℕ) → (∀ t → f t ≡ g t) → allSum s f ≡ allSum s g
sum-cong e₀ f g e = e e₀
sum-cong (sw s) f g e = sum-cong s _ _ (λ t → e (sw t))
sum-cong (cx s) f g e = cong₂ _+_ (e e₀) (cong₂ _+_
  (sum-cong s _ _ (λ t → e (sw t))) (sum-cong s _ _ (λ t → e (cx t))))

shuffle : ∀ a b c d → a + (b + (c + d)) ≡ a + (c + (b + d))
shuffle a b c d = cong (a +_) (trans (sym (+-assoc b c d))
  (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d)))

interchange : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
interchange a b c d = trans (+-assoc a b _) (trans (shuffle a b c d) (sym (+-assoc a c _)))

-- At an active first wire, submasks pair up by toggling that wire.
paired : (s : NZ n) (f g : NZ n → ℕ) → (∀ t → f t + g t ≡ 1) →
         allSum s f + allSum s g ≡ pred₂ (weight s)
paired e₀ f g e = e e₀
paired (sw s) f g e = paired s (λ t → f (sw t)) (λ t → g (sw t)) λ t → e (sw t)
paired (cx s) f g e = trans (interchange (f e₀) _ (g e₀) _)
  (trans (cong₂ _+_ (e e₀) (trans (interchange (allSum s (λ t → f (sw t))) _ (allSum s (λ t → g (sw t))) _)
   (cong₂ _+_ (paired s (λ t → f (sw t)) (λ t → g (sw t)) (λ t → e (sw t)))
              (paired s (λ t → f (cx t)) (λ t → g (cx t)) (λ t → e (cx t))))))
   (sym (+-suc (pred₂ (weight s)) _)))

some : NZ n → Bits n → Bool
some e₀ (a ∷ x) = a
some (sw s) (a ∷ x) = some s x
some (cx s) (true ∷ x) = true
some (cx s) (false ∷ x) = some s x

nonempty : (s : NZ n) → 1 ≤ weight s
nonempty e₀ = s≤s z≤n
nonempty (sw s) = nonempty s
nonempty (cx s) = s≤s z≤n

times : Bool → ℕ → ℕ
times true k = k
times false k = 0

odd : Bits n → NZ n → ℕ
odd x t = digit (dot t x)

count : (s : NZ n) (x : Bits n) →
        allSum s (odd x) ≡ times (some s x) (p₂ (pred (weight s)))
count e₀ (false ∷ x) = refl
count e₀ (true ∷ x) = refl
count (sw s) (a ∷ x) = count s x
count (cx s) (true ∷ x) = cong suc (paired s (odd x) (λ t → digit (dot t x xor true))
  (λ t → pair (dot t x)))
  where
  pair : ∀ a → digit a + digit (a xor true) ≡ 1
  pair false = refl
  pair true = refl
count (cx s) (false ∷ x) =
  trans (cong₂ _+_ (count s x) (trans (sum-cong s (λ t → digit (dot t x xor false)) (odd x)
    (λ t → cong digit (xor-identityʳ (dot t x)))) (count s x))) (step (weight s) (nonempty s) (some s x))
  where
  step : ∀ i → 1 ≤ i → ∀ b → times b (p₂ (pred i)) + times b (p₂ (pred i)) ≡ times b (p₂ i)
  step (suc i) le true = refl
  step (suc i) le false = refl

product : ∀ a b → p₂ a * p₂ b ≡ p₂ (a + b)
product a b = trans (cong₂ _*_ (power-two a) (power-two b))
  (trans (sym (^-distribˡ-+-* 2 a b)) (sym (power-two (a + b))))

capacity : ∀ i → 1 ≤ i → i ≤ suc level → bound i * p₂ (pred i) ≡ M
capacity (suc i) lo (s≤s le) = trans (product (level ∸ i) i) (cong p₂ (m∸n+n≡m le))

bounded : ∀ i → 1 ≤ i → bound i ≤ M
bounded (suc i) lo = subst₂ _≤_ (sym (power-two (level ∸ i))) (sym (power-two level))
                              (^-monoʳ-≤ 2 (m∸n≤m level i))
