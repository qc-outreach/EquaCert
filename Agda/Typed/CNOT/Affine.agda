{-# OPTIONS --safe #-}
module Typed.CNOT.Affine where

open import Data.Bool.Base public using (Bool ; false ; true ; _xor_)
open import Data.Vec.Base public using (Vec ; [] ; _∷_)
open import Data.Nat.Base public using (ℕ ; zero ; suc ; _+_)
open import Data.List.Base as L using (List)
open import Data.Product.Base public using (Σ ; _×_ ; _,_)
open import Relation.Binary.PropositionalEquality as E public using (_≡_ ; refl ; cong ; cong₂)
import Data.Empty
open import Data.Sum.Base public using (_⊎_ ; inj₁ ; inj₂)
open import Data.Fin.Base public using (Fin ; zero ; suc)

variable
  m n k l i j : ℕ

Bits : ℕ → Set
Bits = Vec Bool

-- Coefficients in wire order. The constant term is last.
A : ℕ → Set
A n = Bits (suc n)

K : ∀ {n} → Bool → A n
K {zero} b = b ∷ []
K {suc n} b = false ∷ K b

var : Fin n → A n
var zero = true ∷ K false
var (suc i) = false ∷ var i

infixl 6 _⊞_
_⊞_ : Bits n → Bits n → Bits n
[] ⊞ [] = []
(b ∷ s) ⊞ (c ∷ t) = (b xor c) ∷ (s ⊞ t)

infix 7 _!_
_!_ : A n → Bits n → Bool
_!_ {zero} (b ∷ []) [] = b
_!_ {suc n} (false ∷ a) (_ ∷ x) = a ! x
_!_ {suc n} (true ∷ a) (b ∷ x) = b xor (a ! x)

swap-x : ∀ a b c d → (a xor b) xor (c xor d) ≡ (a xor c) xor (b xor d)
swap-x false false false false = refl
swap-x false false false true = refl
swap-x false false true false = refl
swap-x false false true true = refl
swap-x false true false false = refl
swap-x false true false true = refl
swap-x false true true false = refl
swap-x false true true true = refl
swap-x true false false false = refl
swap-x true false false true = refl
swap-x true false true false = refl
swap-x true false true true = refl
swap-x true true false false = refl
swap-x true true false true = refl
swap-x true true true false = refl
swap-x true true true true = refl
k-eval : ∀ b (x : Bits n) → K b ! x ≡ b
k-eval b [] = refl
k-eval b (_ ∷ x) = k-eval b x

cancel : ∀ b x y → b xor (x xor y) ≡ (b xor x) xor y
cancel false _ _ = refl
cancel true true false = refl
cancel true true true = refl
cancel true false _ = refl

sum-eval : (a b : A n) (x : Bits n) → (a ⊞ b) ! x ≡ (a ! x) xor (b ! x)
sum-eval (_ ∷ []) (_ ∷ []) [] = refl
sum-eval (false ∷ a) (false ∷ b) (_ ∷ x) = sum-eval a b x
sum-eval (true ∷ a) (false ∷ b) (t ∷ x) rewrite sum-eval a b x = cancel t _ _
sum-eval (false ∷ a) (true ∷ b) (t ∷ x) rewrite sum-eval a b x = swap-x false t (a ! x) (b ! x)
sum-eval (true ∷ a) (true ∷ b) (false ∷ x) = sum-eval a b x
sum-eval (true ∷ a) (true ∷ b) (true ∷ x) rewrite sum-eval a b x = E.sym (swap-x true (a ! x) true (b ! x))

triple : (a : A n) (x y z : Bits n) →
  a ! (x ⊞ y ⊞ z) ≡ ((a ! x) xor (a ! y)) xor (a ! z)
triple (false ∷ []) [] [] [] = refl
triple (true ∷ []) [] [] [] = refl
triple (false ∷ a) (_ ∷ x) (_ ∷ y) (_ ∷ z) = triple a x y z
triple (true ∷ a) (b ∷ x) (c ∷ y) (d ∷ z)
  rewrite triple a x y z | swap-x (b xor c) d ((a ! x) xor (a ! y)) (a ! z)
        | swap-x b c (a ! x) (a ! y) = refl

zeros : ∀ n → Bits n
zeros zero = []
zeros (suc n) = false ∷ zeros n

detect : (a : A n) → (∀ x → a ! x ≡ false) → a ≡ K false
detect (a ∷ []) p = cong (_∷ []) (p [])
detect {suc n} (false ∷ a) p = cong (false ∷_) (detect a (λ x → p (false ∷ x)))
detect {suc n} (true ∷ a) p with a ! zeros n | p (false ∷ zeros n) | p (true ∷ zeros n)
... | false | _ | ()
... | true | () | _

find : (P : Bits n → Set) → (∀ x → P x ⊎ (P x → Data.Empty.⊥)) →
          (Σ (Bits n) P) ⊎ (∀ x → P x → Data.Empty.⊥)
find {zero} P dec with dec []
... | inj₁ p = inj₁ ([] , p)
... | inj₂ q = inj₂ λ { [] → q }
find {suc n} P dec with find (λ x → P (false ∷ x)) (λ x → dec (false ∷ x))
... | inj₁ (x , p) = inj₁ (false ∷ x , p)
... | inj₂ q with find (λ x → P (true ∷ x)) (λ x → dec (true ∷ x))
...   | inj₁ (x , p) = inj₁ (true ∷ x , p)
...   | inj₂ r = inj₂ λ { (false ∷ x) → q x ; (true ∷ x) → r x }

open import Data.Unit.Base using (⊤ ; tt)
open import Data.Empty using (⊥ ; ⊥-elim)
open L using ([] ; _∷_ ; _++_)

G : ℕ → Set
G n = List (A n)

Sat : G n → Bits n → Set
Sat [] x = ⊤
Sat (a ∷ g) x = (a ! x ≡ false) × Sat g x

decB : (b c : Bool) → (b ≡ c) ⊎ (b ≡ c → ⊥)
decB false false = inj₁ refl
decB true true = inj₁ refl
decB false true = inj₂ λ ()
decB true false = inj₂ λ ()

decS : (g : G n) (x : Bits n) → Sat g x ⊎ (Sat g x → ⊥)
decS [] x = inj₁ tt
decS (a ∷ g) x with decB (a ! x) false | decS g x
... | inj₁ p | inj₁ q = inj₁ (p , q)
... | inj₂ p | _ = inj₂ (λ { (e , _) → p e })
... | _ | inj₂ q = inj₂ (λ { (_ , h) → q h })

sat₃ : (g : G n) (x y z : Bits n) → Sat g x → Sat g y → Sat g z → Sat g (x ⊞ y ⊞ z)
sat₃ [] x y z p q r = tt
sat₃ (a ∷ g) x y z (u , p) (v , q) (w , r) =
  E.trans (triple a x y z) (cong₂ _xor_ (cong₂ _xor_ u v) w) , sat₃ g x y z p q r

-- A linear combination of constraints, independent of circuit syntax.
data Span {n} : G n → A n → Set where
  zero' : ∀ {g} → Span g (K false)
  here : ∀ {g a} → Span (a ∷ g) a
  there : ∀ {g a b} → Span g a → Span (b ∷ g) a
  plus : ∀ {g a b} → Span g a → Span g b → Span g (a ⊞ b)

undo : (a b : Bits n) → a ⊞ (a ⊞ b) ≡ b
undo [] [] = refl
undo (false ∷ a) (c ∷ b) = cong (c ∷_) (undo a b)
undo (true ∷ a) (false ∷ b) = cong (false ∷_) (undo a b)
undo (true ∷ a) (true ∷ b) = cong (true ∷_) (undo a b)

Must : G n → A n → Set
Must g a = ∀ x → Sat g x → a ! x ≡ false

either : (g : G n) (a : A n) → Must g a ⊎ (Σ (Bits n) λ x → Sat g x × (a ! x ≡ true))
either g a with find (λ x → Sat g x × (a ! x ≡ true)) test
  where
    test : ∀ x → (Sat g x × (a ! x ≡ true)) ⊎ ((Sat g x × (a ! x ≡ true)) → ⊥)
    test x with decS g x | decB (a ! x) true
    ... | inj₁ p | inj₁ q = inj₁ (p , q)
    ... | inj₂ p | _ = inj₂ λ { (e , _) → p e }
    ... | _ | inj₂ p = inj₂ λ { (_ , e) → p e }
... | inj₁ p = inj₂ p
... | inj₂ p = inj₁ λ x sx → no (a ! x) (λ q → p x (sx , q))
  where
    no : ∀ b → (b ≡ true → ⊥) → b ≡ false
    no false _ = refl
    no true k = ⊥-elim (k refl)

-- If b=0 is essential in deriving a=0, removing that guard makes
-- b+a identically zero. Use closure under x+y+z instead of matrices.
pivot : (g : G n) (a b : A n) (x y : Bits n) → Sat g x → Sat g y →
        b ! x ≡ false → a ! y ≡ true → Must (b ∷ g) a → Must g (b ⊞ a)
pivot g a b x y sx sy bx ay must z sz rewrite sum-eval b a z = go (b ! z) (a ! z) refl refl
  where
    impossible : false ≡ true → ⊥
    impossible ()
    by : b ! y ≡ true
    by with decB (b ! y) false
    ... | inj₁ p = ⊥-elim (impossible (E.trans (E.sym (must y (p , sy))) ay))
    ... | inj₂ p with b ! y
    ...   | true = refl
    ...   | false = ⊥-elim (p refl)
    go : ∀ i j → b ! z ≡ i → a ! z ≡ j → i xor j ≡ false
    go false _ bz az = E.trans (E.sym az) (must z (bz , sz))
    go true true bz az = refl
    go true false bz az = ⊥-elim (impossible (E.trans (E.sym (must (x ⊞ y ⊞ z)
        (E.trans (triple b x y z) (cong₂ _xor_ (cong₂ _xor_ bx by) bz) , sat₃ g x y z sx sy sz)))
        (E.trans (triple a x y z) (cong₂ _xor_ (cong₂ _xor_ (must x (bx , sx)) ay) az))))

span : (g : G n) (a : A n) (x : Bits n) → Sat g x → Must g a → Span g a
span [] a x sx p rewrite detect a (λ y → p y tt) = zero'
span (b ∷ g) a x (bx , sx) p with either g a
... | inj₁ q = there (span g a x sx q)
... | inj₂ (y , sy , ay) = E.subst (Span (b ∷ g)) (undo b a)
    (plus here (there (span g (b ⊞ a) x sx (pivot g a b x y sx sy bx ay p))))

contradiction : (g : G n) → (∀ x → Sat g x → ⊥) → Span g (K true)
contradiction [] p = ⊥-elim (p (zeros _) tt)
contradiction (a ∷ g) p with find (Sat g) (decS g)
... | inj₂ q = there (contradiction g q)
... | inj₁ (x , sx) = E.subst (Span (a ∷ g)) (undo a (K true))
     (plus here (there (span g (a ⊞ K true) x sx q)))
  where
    q : Must g (a ⊞ K true)
    q y sy rewrite sum-eval a (K true) y | k-eval true y with decB (a ! y) false
    ... | inj₁ w = ⊥-elim (p y (w , sy))
    ... | inj₂ w with a ! y
    ...   | true = refl
    ...   | false = ⊥-elim (w refl)
