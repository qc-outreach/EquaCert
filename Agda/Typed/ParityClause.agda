{-# OPTIONS --safe #-}
-- The Category CNOT, Definitions C.13–14 and Lemma C.17.
module Typed.ParityClause where

open import Typed.CNOT.Source
open import Typed.CNOT.Row using (row)
open import Typed.CNOT.Dagger using (dagger)
open import Typed.Latch using (latchable ; as-domain)
open import Typed.Idempotents using (Idempotent ; Restriction ; repeat-test)
open import Data.Bool.Properties using (xor-assoc ; xor-identityʳ)
open import Data.List.Base as L using (List)
open import Data.Vec.Base using (lookup)
open import Data.Maybe.Base using (Maybe)
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality using (sym)
open C using (Circuit ; id ; box ; _▷_ ; _⊗_)

-- Position zero names the first data wire below the clause wire.
-- Route the clause wire beside its control and restore all positions.
literal : Fin n → Circuit (suc n) (suc n)
literal {suc n} zero = (box swap ▷ box cx ▷ box swap) ⊗ id {n}
literal {suc n} (suc i) =
  (box swap ⊗ id {n}) ▷ (id {1} ⊗ literal i) ▷ (box swap ⊗ id {n})

literal-ok : (i : Fin n) (b : Bool) (x : Bits n) →
  eval (literal i) (b ∷ x) ≡ just ((b xor lookup x i) ∷ x)
literal-ok zero b (v ∷ x) = refl
literal-ok (suc i) b (v ∷ x) rewrite literal-ok i b x = refl

parity : List (Fin n) → Bits n → Bool
parity L.[] x = false
parity (i L.∷ is) x = lookup x i xor parity is x

literals : List (Fin n) → Circuit (suc n) (suc n)
literals L.[] = id
literals (i L.∷ is) = literal i ▷ literals is

literals-ok : (is : List (Fin n)) (b : Bool) (x : Bits n) →
  eval (literals is) (b ∷ x) ≡ just ((b xor parity is x) ∷ x)
literals-ok L.[] b x rewrite xor-identityʳ b = refl
literals-ok (i L.∷ is) b x rewrite literal-ok i b x
  | literals-ok is (b xor lookup x i) x | xor-assoc b (lookup x i) (parity is x) = refl

-- Use the width-zero row compiler to prepare a constant bit.
-- Its dagger tests that bit. A clause starts with zero and tests b.
private
  bit : Bool → Circuit 0 1
  bit b = row {0} (b ∷ [])

clause : List (Fin n) → Bool → Circuit n n
clause {n} is b =
  (bit false ⊗ id {n}) ▷ literals is ▷ (dagger (bit b) ⊗ id {n})

private
  compare-bit : Bool → Bool → Bits n → Maybe (Bits n)
  compare-bit false false x = just x
  compare-bit true  true  x = just x
  compare-bit false true  x = nothing
  compare-bit true  false x = nothing

  computed : (is : List (Fin n)) (b : Bool) (x : Bits n) →
    eval (clause is b) x ≡ compare-bit (parity is x) b x
  computed is b x rewrite literals-ok is false x with parity is x | b
  ... | false | false = refl
  ... | true  | true  = refl
  ... | false | true  = refl
  ... | true  | false = refl

accept : (is : List (Fin n)) (b : Bool) (x : Bits n) →
         parity is x ≡ b → eval (clause is b) x ≡ just x
accept is b x p rewrite computed is b x | p with b
... | false = refl
... | true = refl

only : (is : List (Fin n)) (b : Bool) (x y : Bits n) →
       eval (clause is b) x ≡ just y → (y ≡ x) × (parity is x ≡ b)
only is b x y p rewrite computed is b x with parity is x | b
... | false | false = sym (choose p) , refl
... | true  | true  = sym (choose p) , refl
... | false | true  with p
...   | ()
only is b x y p | true | false with p
...   | ()

clause-restriction : (is : List (Fin n)) (b : Bool) → Restriction (clause is b)
clause-restriction is b = as-domain (clause is b)
  (latchable (clause is b) (λ x y p → proj₁ (only is b x y p)))

clause-idempotent : (is : List (Fin n)) (b : Bool) → Idempotent (clause is b)
clause-idempotent is b = repeat-test (clause is b) (clause-restriction is b)

module Regression where
  -- Last wire first. The middle bit is not part of this test.
  ends : List (Fin 3)
  ends = suc (suc zero) L.∷ zero L.∷ L.[]

  bits : Bits 3
  bits = false ∷ true ∷ true ∷ []

  accept-odd : eval (clause ends true) bits ≡ just bits
  accept-odd = refl

  reject-even : eval (clause ends false) bits ≡ nothing
  reject-even = refl

  twice : List (Fin 1)
  twice = zero L.∷ zero L.∷ L.[]

  cancel-pair : eval (clause twice false) (true ∷ []) ≡ just (true ∷ [])
  cancel-pair = refl

  repeated-odd : eval (clause twice true) (true ∷ []) ≡ nothing
  repeated-odd = refl

  empty-even : eval (clause L.[] false) [] ≡ just []
  empty-even = refl

  empty-odd : eval (clause L.[] true) [] ≡ nothing
  empty-odd = refl
