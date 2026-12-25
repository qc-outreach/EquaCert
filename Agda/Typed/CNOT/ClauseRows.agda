{-# OPTIONS --safe #-}
-- Affine equations as executable lists of CNOT clauses.
module Typed.CNOT.ClauseRows where

open import Typed.CNOT.Source
import Typed.ParityClause as P
open import Data.List.Base as L using (List)
open import Data.Vec.Base using (lookup)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (sym ; trans)
open C using (Circuit ; id ; _▷_)

Clause : ℕ → Set
Clause n = List (Fin n) × Bool

Form : ℕ → Set
Form n = List (Clause n)

compile : Form n → Circuit n n
compile L.[] = id
compile ((is , b) L.∷ f) = P.clause is b ▷ compile f

-- Coefficients select the controls. The final bit is the target.
selected : A n → List (Fin n)
selected {zero} (b ∷ []) = L.[]
selected {suc n} (false ∷ a) = L.map suc (selected a)
selected {suc n} (true ∷ a) = zero L.∷ L.map suc (selected a)

target : A n → Bool
target {zero} (b ∷ []) = b
target {suc n} (_ ∷ a) = target a

from-rows : G n → Form n
from-rows = L.map (λ a → selected a , target a)

private
  shift : (is : List (Fin n)) (v : Bool) (x : Bits n) →
    P.parity (L.map suc is) (v ∷ x) ≡ P.parity is x
  shift L.[] v x = refl
  shift (i L.∷ is) v x = cong (lookup x i xor_) (shift is v x)

  row-parity : (a : A n) (x : Bits n) →
    P.parity (selected a) x xor target a ≡ a ! x
  row-parity (b ∷ []) [] = refl
  row-parity (false ∷ a) (v ∷ x) rewrite shift (selected a) v x = row-parity a x
  row-parity (true ∷ a) (v ∷ x) rewrite shift (selected a) v x =
    trans (sym (cancel v (P.parity (selected a) x) (target a))) (cong (v xor_) (row-parity a x))

  same : ∀ b c → b xor c ≡ false → b ≡ c
  same false false _ = refl
  same true true _ = refl
  same true false ()
  same false true ()

  self : ∀ b → b xor b ≡ false
  self false = refl
  self true = refl

row-accept : (a : A n) (x : Bits n) → a ! x ≡ false →
             P.parity (selected a) x ≡ target a
row-accept a x p = same _ _ (trans (row-parity a x) p)

row-back : (a : A n) (x : Bits n) → P.parity (selected a) x ≡ target a →
           a ! x ≡ false
row-back a x p = trans (sym (row-parity a x))
  (trans (cong (_xor target a) p) (self (target a)))

check : G n → Circuit n n
check g = compile (from-rows g)

sat-accept : (g : G n) (x : Bits n) → Sat g x → eval (check g) x ≡ just x
sat-accept L.[] x _ = refl
sat-accept (a L.∷ g) x (p , ps)
  rewrite P.accept (selected a) (target a) x (row-accept a x p) = sat-accept g x ps

sat-back : (g : G n) (x y : Bits n) → eval (check g) x ≡ just y → Sat g x
sat-back L.[] x y ok = tt
sat-back (a L.∷ g) x y ok with sequence (P.clause (selected a) (target a)) (check g) x y ok
... | u , p , q with P.only (selected a) (target a) x u p
...   | refl , h = row-back a x h , sat-back g x y q
