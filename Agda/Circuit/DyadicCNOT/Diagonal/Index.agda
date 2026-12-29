{-# OPTIONS --safe --cubical-compatible #-}
open import Data.Bool.Base using (Bool ; false ; true)
open import Data.Nat.Base using (ℕ)
module Circuit.DyadicCNOT.Diagonal.Index (κ₀ : ℕ) (aff : Bool) where

open import Data.Nat.Base using (suc ; zero ; _∸_ ; _≤_ ; s≤s ; _+_ ; _*_ ; _%_)
import Data.Nat.Properties as N
open import Data.Nat.DivMod using (m%n*o≡m*o%[n*o] ; m%n%n≡m%n)
open import Data.Fin.Base using (toℕ)
open import Data.Maybe.Base using (Maybe ; just ; nothing)
import Relation.Binary.PropositionalEquality as E
open E using (_≡_)
open import Word.Base using (ε ; _•_ ; _^_)
open import Circuit.DyadicCNOT.Syntactics κ₀ aff
open import Circuit.DyadicCNOT.Residue κ₀ using (res ; val ; Residue)
open import Circuit.DyadicCNOT.Reasoning κ₀ aff
open import Circuit.DyadicCNOT.Powers κ₀ aff
open import Circuit.DyadicCNOT.Linear.Base κ₀ aff using (NZ ; e₀ ; sw ; cx)
open import Circuit.DyadicCNOT.Diagonal.Calculus κ₀ aff
open import Circuit.DyadicCNOT.Diagonal.Cube κ₀ aff
open import Circuit.DyadicCNOT.Diagonal.Cutoff κ₀ aff using (W ; all-orders)
open import Circuit.DyadicCNOT.Count κ₀ aff using (capacity ; nonempty)
open import Relation.Nullary using (yes ; no)
private variable n m : ℕ

Mask : ℕ → Set
Mask n = Maybe (NZ n)

out add : Mask n → Mask (suc n)
out nothing = nothing
out {suc n} (just v) = just (sw v)
add nothing = just e₀
add {suc n} (just v) = just (cx v)

size : Mask n → ℕ
size nothing = 0
size (just v) = weight v

size-out : (v : Mask n) → size (out v) ≡ size v
size-out nothing = E.refl
size-out {suc n} (just v) = E.refl

size-add : (v : Mask n) → size (add v) ≡ suc (size v)
size-add nothing = E.refl
size-add {suc n} (just v) = E.refl

-- h prior selected coordinates give a column of weight 2^(h-1).
-- The empty mask at h = 0 means the identity, hence order one.
order : ℕ → ℕ
order zero = 1
order (suc h) = bound (suc h)

scaled : ℕ → ℕ → Residue
scaled h a = res (a * p₂ h)

faithful : ∀ h a b → scaled h a ≡ scaled h b → a % order (suc h) ≡ b % order (suc h)
faithful h a b eq with h N.≤? level
... | yes le = N.*-cancelʳ-≡ (a % d) (b % d) q
  (E.trans (normal a) (E.trans (E.cong toℕ eq) (E.sym (normal b))))
  where
  d = bound (suc h)
  q = p₂ h
  cap : d * q ≡ M
  cap = capacity (suc h) (s≤s Data.Nat.Base.z≤n) (s≤s le)
  normal : ∀ i → (i % d) * q ≡ toℕ (scaled h i)
  normal i = E.trans (m%n*o≡m*o%[n*o] i d q)
    (E.trans (E.cong (λ t → (i * q) % suc t) (N.suc-injective cap)) (E.sym (val (i * q))))
... | no gt rewrite N.m≤n⇒m∸n≡0 (N.≰⇒≥ gt) =
  E.trans (one a) (E.sym (one b))
  where
  one : ∀ x → x % 1 ≡ 0
  one zero = E.refl
  one (suc i) = one i

ν : Mask n → Circuit n
ν nothing = ε
ν (just v) = Pz v

F : ℕ → ℕ → Set
F m n = Mask m → Circuit n

fieldD : F m n → Set
fieldD f = ∀ t → Diag (f t)

νD : fieldD {n} ν
νD nothing = id
νD (just v) = atom v

-- Sums over submasks include the empty mask. This makes the
-- decomposition into the two halves of a Boolean cube uniform.
Σf : F m n → Mask m → Circuit n
Σf f nothing = f nothing
Σf f (just v) = f nothing • cube v (λ t → f (just t))

lo hi : F (suc m) n → F m n
lo f v = f (out v)
hi f v = f (out v) • f (add v)

loD : {f : F (suc m) n} → fieldD f → fieldD (lo f)
loD p v = p (out v)
hiD : {f : F (suc m) n} → fieldD f → fieldD (hi f)
hiD p v = pair (p (out v)) (p (add v))

Good : ℕ → F m n → Set
Good {n = n} h f = ∀ v → n ⊢ Σf f v ^ order (size v + h) ≈ ε

initial : Good {n} 0 ν
initial nothing = Width.refl
initial {n = n} (just v) = trans (pow-cong _ left-unit)
  (trans (refl' (E.cong (W v ^_) (E.trans (E.cong order (N.+-identityʳ (weight v)))
                                          (step (weight v) (nonempty v))))) (all-orders v))
  where
  open Width n
  open Pow n
  step : ∀ i → 1 ≤ i → order i ≡ bound i
  step (suc _) _ = E.refl

low : ∀ h (f : F (suc m) n) → Good h f → Good h (lo f)
low h f p nothing = p nothing
low {suc m} h f p (just v) = p (just (sw v))

upper : ∀ h (f : F (suc m) n) → fieldD f → Good h f → Good (suc h) (hi f)
upper h f d p nothing = p (just e₀)
upper {suc m} {n} h f d p (just v) =
  trans (pow-cong _ (trans (back _ (distribute v
          (λ t → f (just (sw t))) (λ t → f (just (cx t)))
          (λ t → d (just (sw t))) (λ t → d (just (cx t))))) assoc))
    (trans (refl' (E.cong (λ i → Σf f (just (cx v)) ^ order i) (N.+-suc (weight v) h)))
      (p (just (cx v))))
  where
  open Width n
  open Pow n
  open Fold n
