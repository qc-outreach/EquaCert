{-# OPTIONS --safe #-}
-- The elementary row addition used in the proof of Theorem C.19.
module Typed.ClauseAddition where

open import Typed.CNOT.Source
open import Typed.CNOT.Faithful using (_≋_)
open import Typed.CNOT.Sound using (correct ; sound)
open import Typed.CNOT.ClauseRows using (check ; sat-accept ; sat-back)
import Typed.CNOT.Evaluate as E
open import Data.List.Base as L using (_++_)
open import Data.Product.Base using (proj₁)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (sym ; trans ; subst)

reject : (g : G n) (x : Bits n) → ¬ Sat g x → eval (check g) x ≡ nothing
reject g x no with eval (check g) x in p
... | nothing = refl
... | just y = ⊥-elim (no (sat-back g x y p))

-- Transfer equivalence of constraint systems to derivable equality.
same-tests : (g h : G n) → (∀ x → Sat g x → Sat h x) → (∀ x → Sat h x → Sat g x) →
             lift 0 (check g) ≋ lift 0 (check h)
same-tests g h to from = proj₁ (correct (check g) (check h)) agree
  where
    agree : check g ≃ check h
    agree x with decS g x
    ... | inj₁ p = trans (sat-accept g x p) (sym (sat-accept h x (to x p)))
    ... | inj₂ q = trans (reject g x q) (sym (reject h x (λ p → q (from x p))))

-- Only the other rows may contribute to a. Including the row being
-- changed would allow a constraint to cancel itself and disappear.
add-consequence : (pre post : G n) (a b : A n) → Span (pre ++ post) a →
  lift 0 (check (pre ++ b L.∷ post)) ≋ lift 0 (check (pre ++ (a ⊞ b) L.∷ post))
add-consequence {n} pre post a b witness =
  same-tests (rows b) (rows (a ⊞ b)) (add b) undo-add
  where
    rows : A n → G n
    rows c = pre ++ c L.∷ post

    add : (c : A n) (x : Bits n) → Sat (rows c) x → Sat (rows (a ⊞ c)) x
    add c x p with E.unpair n pre (c L.∷ post) x p
    ... | left , q , right = E.pair n pre ((a ⊞ c) L.∷ post) x left
        (trans (sum-eval a c x) (cong₂ _xor_ zero-a q) , right)
      where
        zero-a : a ! x ≡ false
        zero-a = E.holds n witness x (E.pair n pre post x left right)

    undo-add : ∀ x → Sat (rows (a ⊞ b)) x → Sat (rows b) x
    undo-add x p = subst (λ c → Sat (rows c) x) (undo a b) (add (a ⊞ b) x p)

-- Keep the source row in place, even when other rows intervene.
add-row : (pre middle post : G n) (a b : A n) →
  lift 0 (check ((pre ++ a L.∷ middle) ++ b L.∷ post)) ≋
  lift 0 (check ((pre ++ a L.∷ middle) ++ (a ⊞ b) L.∷ post))
add-row {n} pre middle post a b =
  add-consequence (pre ++ a L.∷ middle) post a b (kept pre)
  where
    kept : (g : G n) → Span ((g ++ a L.∷ middle) ++ post) a
    kept L.[] = here
    kept (_ L.∷ g) = there (kept g)

module Regression where
  -- Printed example, p. 289. The final bit in each row is the target.
  a b reduced wrong : A 3
  a       = true  ∷ false ∷ true  ∷ true  ∷ []
  b       = true  ∷ true  ∷ false ∷ false ∷ []
  reduced = false ∷ true  ∷ true  ∷ true  ∷ []
  wrong   = false ∷ true  ∷ true  ∷ false ∷ []

  system : A 3 → G 3
  system r = a L.∷ r L.∷ L.[]

  example : lift 0 (check (system b)) ≋ lift 0 (check (system reduced))
  example = add-row L.[] L.[] L.[] a b

  wrong-target : ¬ (lift 0 (check (system b)) ≋ lift 0 (check (system wrong)))
  wrong-target h with sound (check (system b)) (check (system wrong)) h (false ∷ false ∷ true ∷ [])
  ... | ()

  -- Use an unchanged row on each side, skipping another in between.
  context : A 3 → G 3
  context r = K false L.∷ a L.∷ reduced L.∷ r L.∷ K false L.∷ L.[]

  nonadjacent : lift 0 (check (context b)) ≋ lift 0 (check (context reduced))
  nonadjacent = add-row (K false L.∷ L.[]) (reduced L.∷ L.[]) (K false L.∷ L.[]) a b

  duplicate : lift 0 (check (system a)) ≋ lift 0 (check (system (K false)))
  duplicate = add-row L.[] L.[] L.[] a a

  conflict : lift 0 (check (system (true ∷ false ∷ true ∷ false ∷ []))) ≋
             lift 0 (check (system (K true)))
  conflict = add-row L.[] L.[] L.[] a (true ∷ false ∷ true ∷ false ∷ [])

  -- The target row may precede the two rows whose sum is added.
  combination : lift 0 (check (K false L.∷ system b)) ≋ lift 0 (check (reduced L.∷ system b))
  combination = add-consequence L.[] (system b) reduced (K false) (plus here (there here))

  -- In width zero, erasing a lone equation 0 = 1 would turn failure
  -- into success. Its own row must not serve as its justification.
  self-cancellation : ¬ (lift 0 (check {0} (K true L.∷ L.[])) ≋
                        lift 0 (check {0} (K false L.∷ L.[])))
  self-cancellation h with sound (check (K true L.∷ L.[])) (check (K false L.∷ L.[])) h []
  ... | ()
