{-# OPTIONS --safe #-}

module Circuit.Rig.Move where
open import Circuit.Rig.Base public

open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (refl)
private variable
  n : ℕ
  a b : Bool
  p q x y z u v w : U n

-- p transports x to y. Keeping the same p on both sides lets us
-- transport an entire word without repeatedly introducing inverses.
M : U n → U n → U n → Set
M p x y = p · x ≈ y · p

push : p · x ≈ y · q → p · x · z ≈ y · q · z
push m = sym assoc ∙ m ⊙ r ∙ assoc

across : M p x y → M p u v → M p (x · u) (y · v)
across m h = push m ∙ r ⊙ h ∙ sym assoc

chain : M p y z → M q x y → M (p · q) x z
chain m h = assoc ∙ r ⊙ h ∙ push m

mi : M I x x
mi = il ∙ sym ir

cancel : p · p ≈ I → p · p · x ≈ x
cancel t = sym assoc ∙ t ⊙ r ∙ il

unmove : p · p ≈ I → M p x y → M p y x
unmove t h = r ⊙ (sym ir ∙ r ⊙ sym t ∙ sym assoc ∙ sym h ⊙ r ∙ assoc) ∙ cancel t

out : p · p ≈ I → M p x y → p · x · p ≈ y
out t h = push h ∙ r ⊙ t ∙ ir

back : p · p ≈ I → p · x · p ≈ y → M p x y
back t h = r ⊙ (sym ir ∙ r ⊙ sym t ∙ sym assoc) ∙ sym assoc ∙ h ⊙ r

-- Negative functoriality is derived, not a primitive rule.
negative : C false x ≈ X · C true x · X
negative = sym (cancel xx) ∙ r ⊙ (sym ir ∙ r ⊙ sym xx ∙ sym assoc) ∙
           r ⊙ assoc ⊙ r ∙ r ⊙ colour ⊙ r

ci : (a : Bool) → C {n} a I ≈ I
ci true = identity
ci false = negative ∙ r ⊙ identity ⊙ r ∙ r ⊙ il ∙ xx

cd : (a : Bool) → C a (x · y) ≈ C a x · C a y
cd true = composition
cd false = negative ∙ r ⊙ composition ⊙ r ∙ r ⊙ assoc ∙
           r ⊙ r ⊙ sym (cancel xx) ∙ r ⊙ sym assoc ∙ sym assoc ∙ sym negative ⊙ sym negative

cc : (a : Bool) → M p x y → M (C a p) (C a x) (C a y)
cc a h = sym (cd a) ∙ c a h ∙ cd a

lift : (a : Bool) → M p x y → M (L p) (C a x) (C a y)
lift false h = sym split ⊙ r ∙ chain (cc false h) (sym apart) ∙ r ⊙ split
lift true h = sym split ⊙ r ∙ chain apart (cc true h) ∙ r ⊙ split

toggle : (a : Bool) → M X (C a x) (C (not a) x)
toggle false = back xx colour
toggle true = unmove xx (back xx colour)

separate : ∀ a b → a ≢ b → M (C a x) (C b y) (C b y)
separate true true ne = ⊥-elim (ne refl)
separate true false ne = sym apart
separate false true ne = apart
separate false false ne = ⊥-elim (ne refl)

-- Transport the positive coherence relation (h) through a change
-- of control colour. This handles both polarities without assuming
-- any mixed-polarity coherence equation.
-- Move a control flip through a swap, then cancel at the left.
clear : p · p ≈ I → p · x ≈ p · y → x ≈ y
clear t e = sym (cancel t) ∙ r ⊙ e ∙ cancel t

across-first : M S (C a (C b x)) (C b (C a x)) →
               M S (C (not a) (C b x)) (C b (C (not a) x))
across-first {a = a} {b} h =
  clear (sym ld ∙ l xx ∙ li)
    (push (sym (unmove ss sx)) ∙
     r ⊙ unmove xx (toggle a) ∙
     push h ∙
     r ⊙ unmove ss sx ∙
     sym (push (lift b (unmove xx (toggle a)))))

switch : (a b : Bool) → M S (C a (C b x)) (C b (C a x))
switch true true = coh
switch false true = across-first {a = true} {true} coh
switch true false = unmove ss (across-first {a = true} {true} coh)
switch false false = across-first {a = true} {false} (unmove ss (across-first {a = true} {true} coh))
