{-# OPTIONS --safe #-}
open import Data.Nat.Base using (ℕ)
module Typed.CNOT.Evaluate (n : ℕ) where

open import Typed.CNOT.Guards n public
open import Typed.CNOT.Source public using (module C ; module B ; eval ; _≃_ ; just ; nothing ; prep ; assertion ; cx ; swap ; choose ; sequence ; parallel ; both-ok)
import Typed.CNOT.Source as Src
import Data.Nat.Base
import Typed.Partial
module RR = Typed.Partial.Maps (A n)
open import Data.Vec.Base using (_++_ ; take ; drop)
open import Data.List.Base as L using ([] ; _∷_)
open import Data.Unit.Base using (tt)
import Relation.Binary.PropositionalEquality as E

Lft : C.Circuit i j → Circuit i j
Lft = Src.lift n

combine : ∀ (v r : G n) → test (v L.++ r) ≈ test v ⊗ test r
combine [] r = sym (axiom left)
combine (a′ ∷ v) r = par refl (combine v r) ◆ sym sc-assoc

pair : ∀ (v r : G n) (y : Bits n) → Sat v y → Sat r y → Sat (v L.++ r) y
pair [] r y p′ q′ = q′
pair (a′ ∷ v) r y (u′ , p′) q′ = u′ , pair v r y p′ q′

unpair : ∀ (v r : G n) (y : Bits n) → Sat (v L.++ r) y → Sat v y × Sat r y
unpair [] r y p′ = tt , p′
unpair (a′ ∷ v) r y (u′ , p′) with unpair v r y p′
... | q′ , s′ = (u′ , q′) , s′

write-split : (v : Rows i) (r : Rows j) → writes (v ++ r) ≈ writes v ⊗ writes r
write-split [] r = sym (axiom left)
write-split (a′ ∷ v) r = par refl (write-split v r) ◆ sym (axiom assoc₁)

val-split : (v : Rows i) (r : Rows j) (y : Bits n) → values (v ++ r) y ≡ values v y ++ values r y
val-split [] r y = E.refl
val-split (a′ ∷ v) r y = cong ((a′ ! y) ∷_) (val-split v r y)

record Result (F : C.Circuit i j) (v : Rows i) : Set where
  constructor result
  field
    req : G n
    ans : Rows j
    prove : writes v ▷ Lft F ≈ test req ⊗ writes ans
    ok : ∀ y → Sat req y → eval F (values v y) ≡ just (values ans y)
    back : ∀ y ys → eval F (values v y) ≡ just ys → Sat req y

sequential : ∀ (F : C.Circuit i j) (H : C.Circuit j k) (v : Rows i)
    (r : Result F v) → Result H (Result.ans r) → Result (F C.▷ H) v
sequential F H v (result J t′ pf ok back) (result J′ y′ ph ok′ back′) =
    result (J L.++ J′) y′ (sym assoc ◆ seq pf refl ◆ sc-l ◆ par refl ph
      ◆ sym sc-assoc ◆ par (sym (combine J J′)) refl) good rev
  where
    good : ∀ y → Sat (J L.++ J′) y → eval (F C.▷ H) (values v y) ≡ just (values y′ y)
    good y q′ with unpair J J′ y q′
    ... | p₁ , p₂ rewrite ok y p₁ = ok′ y p₂
    rev : ∀ y ys → eval (F C.▷ H) (values v y) ≡ just ys → Sat (J L.++ J′) y
    rev y ys pr with sequence F H (values v y) ys pr
    ... | u₁ , e₁ , e₂ with back y u₁ e₁
    ...   | p₁ = pair J J′ y p₁ (back′ y ys (E.trans (cong (eval H) (choose (E.trans (E.sym (ok y p₁)) e₁))) e₂))

together : ∀ (F : C.Circuit i j) (H : C.Circuit k l) (v : Rows i) (r : Rows k)
   → Result F v → Result H r → Result (F C.⊗ H) (v ++ r)
together F H v r (result J t′ pf ok back) (result J′ y′ ph ok′ back′) =
    result (J L.++ J′) (t′ ++ y′)
    (seq (write-split v r) refl ◆ sym interchange ◆ par pf ph
      ◆ axiom assoc₀ ◆ par refl (axiom shift) ◆ sym sc-assoc
      ◆ par (sym (combine J J′)) (sym (write-split t′ y′))) good rev
  where
    good : ∀ y → Sat (J L.++ J′) y → eval (F C.⊗ H) (values (v ++ r) y) ≡ just (values (t′ ++ y′) y)
    good y q′ rewrite val-split v r y | val-split t′ y′ y with unpair J J′ y q′
    ... | p₁ , p₂ = both-ok F H (values v y) (values r y) (ok y p₁) (ok′ y p₂)
    rev : ∀ y ys → eval (F C.⊗ H) (values (v ++ r) y) ≡ just ys → Sat (J L.++ J′) y
    rev y ys pr rewrite val-split v r y with parallel F H (values v y) (values r y) ys pr
    ... | u₁ , u₂ , e₁ , e₂ , _ = pair J J′ y (back y u₁ e₁) (back′ y u₂ e₂)

assert : ∀ v → emit v ▷ t ≈ guard (v ⊞ K true)
assert v = sym (seq (sym (emit-add v (K true))) refl ◆ assoc ◆ seq refl (seq (k1 (λ i → i)) refl ◆ del xx))

run : (F : C.Circuit i j) (v : Rows i) → Result F v
run C.id v = result [] v (right-unit ◆ sym (axiom left)) (λ y _ → E.refl) (λ _ _ _ → tt)
run (C.box prep) [] = result [] (K true ∷ [])
    (left-unit ◆ sym (axiom left ◆ axiom bare ◆ e1)) good (λ _ _ _ → tt)
  where
    good : ∀ (y : Bits n) → Sat [] y → Src.apply prep [] ≡ just (values (K true ∷ []) y)
    good y sy = cong (λ j → just (j ∷ Vec.[])) (E.sym (k-eval true y))
run (C.box assertion) (v ∷ []) = result ((v ⊞ K true) ∷ []) []
    (seq (axiom bare) refl ◆ assert v ◆ sym (axiom s₀ ◆ axiom s₀)) good rev
  where
    good : ∀ y → Sat ((v ⊞ K true) ∷ []) y → Src.apply assertion ((v ! y) ∷ Vec.[]) ≡ just []
    good y (e₁ , _) rewrite sum-eval v (K true) y | k-eval true y with v ! y
    ... | true = E.refl
    ... | false with e₁
    ...   | ()
    rev : ∀ y ys → Src.apply assertion ((v ! y) ∷ Vec.[]) ≡ just ys → Sat ((v ⊞ K true) ∷ []) y
    rev y ys pr rewrite sum-eval v (K true) y | k-eval true y with v ! y
    ... | true = E.refl , tt
    ... | false with pr
    ...   | ()
run (C.box cx) (v ∷ r ∷ []) = result [] (v ∷ (r ⊞ v) ∷ [])
    (seq (par refl (axiom bare)) refl ◆ xor-gate v r ◆ par refl (sym (axiom bare))
      ◆ sym (axiom left)) good (λ _ _ _ → tt)
  where
    good : ∀ y → Sat [] y → Src.apply cx ((v ! y) ∷ (r ! y) ∷ Vec.[]) ≡ just (values (v ∷ (r ⊞ v) ∷ []) y)
    good y sy rewrite sum-eval r v y = E.refl
run (C.box swap) (v ∷ r ∷ []) = result [] (r ∷ v ∷ [])
  (seq (par refl (axiom bare)) (sym (axiom swap1)) ◆ axiom natural ◆ seq (axiom swap0) refl ◆ left-unit
    ◆ par refl (sym (axiom bare)) ◆ sym (axiom left)) (λ y _ → E.refl) (λ _ _ _ → tt)
run (F C.▷ H) v = sequential F H v (run F v) (run H (Result.ans (run F v)))
run (C._⊗_ {m = m} {p = k} F H) v =
   E.subst (Result (F C.⊗ H)) (RR.reassemble m k v)
     (together F H (take m v) (drop m v) (run F (take m v)) (run H (drop m v)))

lookup : Bits i → Fin i → Bool
lookup (y ∷ _) zero = y
lookup (_ ∷ ys) (suc j) = lookup ys j

project : ∀ {i} (y : Bits i) (j : Fin i) → var j ! y ≡ lookup y j
project (false ∷ y) zero = k-eval false y
project (true ∷ y) zero rewrite k-eval false y = E.refl
project (_ ∷ y) (suc j) = project y j

inputs : ∀ {i} → (Fin i → Fin n) → Rows i
inputs {zero} f = []
inputs {suc j} f = var (f zero) ∷ inputs (λ i → f (suc i))

inputs-id : ∀ {i} (y : Bits n) (r : Bits i) (f : Fin i → Fin n) →
       (∀ j → lookup y (f j) ≡ lookup r j) → values (inputs f) y ≡ r
inputs-id y [] f p′ = E.refl
inputs-id y (b′ ∷ r) f p′ = cong₂ _∷_ (E.trans (project y (f zero)) (p′ zero))
  (inputs-id y r (λ i → f (suc i)) (λ i → p′ (suc i)))

source : Rows n
source = inputs (λ i → i)
begin : Circuit 0 n
begin = writes source

lifted : ∀ {m} → C.Circuit n m → Circuit 0 m
lifted F = begin ▷ Lft F

module Compare {m} (F H : C.Circuit n m) (eq : F ≃ H) where
  agree : ∀ y → eval F (values source y) ≡ eval H (values source y)
  agree y = eq (values source y)

  -- If both functions are nowhere defined, each carries an explicit
  -- failed test. Absorption after closing the context suffices.
  split : (lifted F ≈ lifted H) ⊎
    ((lifted F ≈ z ⊗ lifted F) × (lifted H ≈ z ⊗ lifted H))
  split with run F source | run H source
  ... | result J T pf ok back | result Y U ph ok′ back′ with find (Sat J) (decS J)
  ...   | inj₁ (x₀ , p₁) = inj₁ (pf ◆ writes-agree J x₀ p₁ T U same ◆ par guard-eq refl ◆ sym ph)
    where
      forward : ∀ y → Sat J y → eval H (values source y) ≡ just (values T y)
      forward y p′ = E.trans (E.sym (agree y)) (ok y p′)
      implication : ∀ y → Sat J y → Sat Y y
      implication y p′ = back′ y _ (forward y p′)
      reverse : ∀ y → Sat Y y → Sat J y
      reverse y p′ = back y _ (E.trans (agree y) (ok′ y p′))
      same : ∀ y → Sat J y → values T y ≡ values U y
      same y p′ = choose (E.trans (E.sym (forward y p′)) (ok′ y (implication y p′)))
      guard-eq : test J ≈ test Y
      guard-eq = sym (subset J Y x₀ p₁ implication) ◆ axiom sc ◆ subset Y J x₀ (implication x₀ p₁) reverse
  ...   | inj₂ q′ = inj₂
      ((pf ◆ par (unsat J q′) refl ◆ sc-assoc ◆ par refl (sym pf)) ,
       (ph ◆ par (unsat Y (λ y v → q′ y (back y _ (E.trans (agree y) (ok′ y v))))) refl
            ◆ sc-assoc ◆ par refl (sym ph)))
