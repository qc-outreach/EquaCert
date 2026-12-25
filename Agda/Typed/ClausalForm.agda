{-# OPTIONS --safe #-}
-- The Category CNOT, Definition C.15 and Proposition C.18.
module Typed.ClausalForm where

open import Typed.CNOT.Source
open import Typed.CNOT.ClauseRows public
open import Typed.CNOT.Dagger using (reverse-ok)
open import Typed.CNOT.Faithful using (_≋_ ; module D)
open import Typed.CNOT.Sound using (correct)
open import Typed.DomainTests using (domain)
open import Typed.Latch using (Fixes ; latchable ; as-domain)
open import Typed.Restriction using (domain-cong)
open import Typed.Idempotents using (Restriction)
import Typed.ParityClause as P
import Typed.CNOT.Evaluate as E
open import Data.List.Base as L using ()
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality using (sym ; trans)
open C using (Circuit ; id ; box ; _▷_ ; _⊗_)

-- C.18(ii) applies to all lists, including clauses that repeat a control.
compile-fixes : (f : Form n) → Fixes (compile f)
compile-fixes L.[] x y p = sym (choose p)
compile-fixes ((is , b) L.∷ f) x y p with sequence (P.clause is b) (compile f) x y p
... | u , q , r = trans (compile-fixes f u y r) (proj₁ (P.only is b x u q))

clausal-restriction : (f : Form n) → Restriction (compile f)
clausal-restriction f = as-domain (compile f) (latchable (compile f) (compile-fixes f))

-- Run the symbolic evaluator once on the formal input wires.
requirements : Circuit n m → G n
requirements {n} U = E.Result.req (E.run n U (E.source n))

extract : Circuit n m → Form n
extract U = from-rows (requirements U)

private
  inputs-id : (x : Bits n) → E.values n (E.source n) x ≡ x
  inputs-id {n} x = E.inputs-id n x x (λ i → i) (λ i → refl)

  succeeds : (U : Circuit n m) (x : Bits n) → Sat (requirements U) x →
    Σ (Bits m) λ y → eval U x ≡ just y
  succeeds {n} U x h = _ , trans (sym (cong (eval U) (inputs-id x)))
    (E.Result.ok (E.run n U (E.source n)) x h)

  required : (U : Circuit n m) (x : Bits n) (y : Bits m) →
    eval U x ≡ just y → Sat (requirements U) x
  required {n} U x y p = E.Result.back (E.run n U (E.source n)) x y
    (trans (cong (eval U) (inputs-id x)) p)

-- For a general circuit the clauses give its domain, not its outputs.
domain-form : (U : Circuit n m) → lift 0 (domain U) ≋ lift 0 (compile (extract U))
domain-form U = proj₁ (correct (domain U) (compile (extract U))) agree
  where
    agree : domain U ≃ compile (extract U)
    agree x with eval U x in p
    ... | just y = trans (reverse-ok U x y p) (sym (sat-accept (requirements U) x (required U x y p)))
    ... | nothing with eval (compile (extract U)) x in q
    ...   | nothing = refl
    ...   | just z with succeeds U x (sat-back (requirements U) x z q)
    ...     | y , h with trans (sym p) h
    ...       | ()

InClausalForm : Circuit n n → Set
InClausalForm {n} U = Σ (Form n) λ f → lift 0 U ≋ lift 0 (compile f)

-- C.18(i) returns the actual list with its derivation.
decompose : (U : Circuit n n) → Restriction U → InClausalForm U
decompose U h = extract U , D.trans h (domain-form U)

-- Transport C.18(ii) along the given derivation.
recover : (U : Circuit n n) → InClausalForm U → Restriction U
recover U (f , p) = D.trans p (D.trans (clausal-restriction f)
  (D.sym (domain-cong U (compile f) p)))

clausal-form : (U : Circuit n n) →
  (Restriction U → InClausalForm U) × (InClausalForm U → Restriction U)
clausal-form U = decompose U , recover U

module Regression where
  import Typed.Idempotents as I
  open import Relation.Nullary using (¬_)

  empty : extract (id {0}) ≡ L.[]
  empty = refl

  odd : Circuit 2 1
  odd = box cx ▷ (id {1} ⊗ box assertion)

  from-circuit : extract odd ≡ ((zero L.∷ suc zero L.∷ L.[]) , true) L.∷ L.[]
  from-circuit = refl

  one : Clause 1
  one = (zero L.∷ L.[]) , true

  twice : Form 1
  twice = one L.∷ one L.∷ L.[]

  duplicate : eval (compile twice) (true ∷ []) ≡ just (true ∷ [])
  duplicate = refl

  inconsistent : Form 1
  inconsistent = ((zero L.∷ L.[]) , false) L.∷ twice

  impossible : (x : Bits 1) → eval (compile inconsistent) x ≡ nothing
  impossible (false ∷ []) = refl
  impossible (true ∷ []) = refl

  -- SWAP has an empty list of requirements but does not fix 01.
  swap-has-no-clauses : ¬ InClausalForm (box swap)
  swap-has-no-clauses h = I.Regression.swap-not-idempotent
    (I.repeat-test (box swap) (recover (box swap) h))

  swap-domain : extract (box swap) ≡ L.[]
  swap-domain = refl

  total-with-test : extract (box prep ▷ box assertion) ≡ (L.[] , false) L.∷ L.[]
  total-with-test = refl
