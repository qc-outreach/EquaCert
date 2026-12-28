{-# OPTIONS --cubical-compatible --safe #-}

-- A failed branch makes the whole parallel or sequential circuit fail.
-- Pointwise equality avoids assuming function extensionality.
module Circuit.Semantics.Partial where

open import Data.Bool.Base using (Bool)
open import Data.Maybe.Base using (Maybe ; just ; nothing ; _>>=_ ; zipWith)
open import Data.Nat.Base using (ℕ ; _+_)
open import Data.Product.Base using (proj₂)
open import Data.Vec.Base using (Vec ; [] ; _∷_ ; _++_ ; take ; drop ; splitAt)
import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_)
import Circuit.Typed.Ancilla as A
import Circuit.Semantics.Model as M

module Maps (X : Set) where
  private variable
    i j k l m n p q : ℕ

  V : ℕ → Set
  V = Vec X

  Map : ℕ → ℕ → Set
  Map m n = V m → Maybe (V n)

  infix 4 _∼_
  _∼_ : Map m n → Map m n → Set
  f ∼ g = ∀ xs → f xs ≡ g xs

  thenM : Map m n → Map n p → Map m p
  thenM f g xs = f xs >>= g

  both : Map m n → Map p q → Map (m + p) (n + q)
  both {m} f g xs = zipWith _++_ (f (take m xs)) (g (drop m xs))

  then-cong : ∀ {f g : Map m n} {h t : Map n p} →
              f ∼ g → h ∼ t → thenM f h ∼ thenM g t
  then-cong {g = g} eq eq′ xs rewrite eq xs with g xs
  ... | nothing = Eq.refl
  ... | just ys = eq′ ys

  both-cong : ∀ {f g : Map m n} {h t : Map p q} →
              f ∼ g → h ∼ t → both f h ∼ both g t
  both-cong {m} eq eq′ xs = Eq.cong₂ (zipWith _++_) (eq (take m xs)) (eq′ (drop m xs))

  associative : (f : Map i j) (g : Map j k) (h : Map k l) →
              thenM (thenM f g) h ∼ thenM f (thenM g h)
  associative f g h xs with f xs
  ... | nothing = Eq.refl
  ... | just ys = Eq.refl

  right : (f : Map m n) → thenM f just ∼ f
  right f xs with f xs
  ... | nothing = Eq.refl
  ... | just ys = Eq.refl

  -- Both directions of the correspondence between a register and its
  -- two blocks are needed. Reassembly gives tensor-id, splitting gives
  -- interchange at the intermediate widths.
  reassemble : ∀ m n (xs : V (m + n)) → take m xs ++ drop m xs ≡ xs
  reassemble m n xs = Eq.sym (proj₂ (proj₂ (splitAt m xs)))

  first : (xs : V m) (ys : V n) → take m (xs ++ ys) ≡ xs
  first [] ys = Eq.refl
  first (x ∷ xs) ys = Eq.cong (x ∷_) (first xs ys)

  second : (xs : V m) (ys : V n) → drop m (xs ++ ys) ≡ ys
  second [] ys = Eq.refl
  second (x ∷ xs) ys = second xs ys

  exchange : (g : Map j k) (t : Map n p) (u : Maybe (V j)) (v : Maybe (V n)) →
    zipWith _++_ (u >>= g) (v >>= t) ≡ (zipWith _++_ u v >>= both g t)
  exchange g t nothing v = Eq.refl
  exchange g t (just xs) (just ys) rewrite first xs ys | second xs ys = Eq.refl
  exchange g t (just xs) nothing with g xs
  ... | nothing = Eq.refl
  ... | just ys = Eq.refl

  model : M.Model
  model = record
    { Hom = Map
    ; _≈_ = _∼_
    ; unit = just
    ; _∙_ = thenM
    ; _⊕_ = both
    ; refl = λ xs → Eq.refl
    ; sym = λ p xs → Eq.sym (p xs)
    ; trans = λ p q xs → Eq.trans (p xs) (q xs)
    ; seq = then-cong
    ; par = both-cong
    ; assoc = λ {f = f} {g} {h} → associative f g h
    ; left-unit = λ xs → Eq.refl
    ; right-unit = λ {f = f} → right f
    ; tensor-id = λ {m n} xs → Eq.cong just (reassemble m n xs)
    ; interchange = λ {i = i} {f = f} {g} {h} {t} xs →
        exchange g t (f (take i xs)) (h (drop i xs))
    }

-- Reuse the gate table and the two local checks from the ancilla example.
module B = Maps Bool
open A.D
module I = M.Interpret B.model A.Gate (λ g → A.run (box g))
module T = Theory A.R

agree : ∀ {m n} (f : Circuit m n) → I.eval f B.∼ A.run f
agree id xs = Eq.refl
agree (box g) xs = Eq.refl
agree (f ▷ g) = B.then-cong (agree f) (agree g)
agree (f ⊗ g) = B.both-cong (agree f) (agree g)

valid : I.Valid A.R
valid {f = f} {g} p xs =
  Eq.trans (agree f xs) (Eq.trans (A.rule-sound p xs) (Eq.sym (agree g xs)))

sound : ∀ {m n} {f g : Circuit m n} → f T.≈ g → A.run f B.∼ A.run g
sound {f = f} {g} p xs =
  Eq.trans (Eq.sym (agree f xs)) (Eq.trans (I.sound A.R valid p xs) (agree g xs))

-- Soundness also rules out a tempting but invalid reverse cancellation.
open import Data.Bool.Base using (false ; true)
open import Data.Empty using (⊥)

reverse-not-id : ((A.merge ▷ A.copy) T.≈ id) → ⊥
reverse-not-id p with sound p (false ∷ true ∷ [])
... | ()
