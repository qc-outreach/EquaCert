{-# OPTIONS --safe #-}
module Typed.CNOT.Sound where

open import Typed.CNOT.Routing
import Typed.CNOT.Check as Check
open import Typed.CNOT.Faithful using (module Port ; Step ; plain ; retained ; _≋_ ; faithful)
import Typed.CNOT.Source as Src
open Src using (module C ; prep ; assertion ; cx ; swap ; _≃_)
import Relation.Binary.PropositionalEquality as E
open W 0
module Q = Check []
open Q.I using (eval)

lift-eval : (zs : Bits n) (U : C.Circuit i j) → Check.I.eval zs (Src.lift n U) B.∼ Src.eval U
lift-eval zs C.id xs = E.refl
lift-eval zs (C.box prep) [] = E.refl
lift-eval zs (C.box assertion) (false ∷ []) = E.refl
lift-eval zs (C.box assertion) (true ∷ []) = E.refl
lift-eval zs (C.box cx) (a ∷ b ∷ []) = E.refl
lift-eval zs (C.box swap) (a ∷ b ∷ []) = E.refl
lift-eval zs (U C.▷ V) = B.then-cong (lift-eval zs U) (lift-eval zs V)
lift-eval zs (U C.⊗ V) = B.both-cong (lift-eval zs U) (lift-eval zs V)

dup-eval : ∀ i (xs : Bits i) → eval (Δ i) xs ≡ just (xs ++ xs)
dup-eval zero [] = E.refl
dup-eval (suc i) (false ∷ xs) = E.trans
   (cong (gather 1 i (just (false ∷ false ∷ []))) (dup-eval i xs))
   (sw-ok (false ∷ []) (false ∷ []) xs xs)
dup-eval (suc i) (true ∷ xs) = E.trans
   (cong (gather 1 i (just (true ∷ true ∷ []))) (dup-eval i xs))
   (sw-ok (true ∷ []) (true ∷ []) xs xs)

module Named {n} (zs : Bits n) where
  module P = Port n
  module H = Check zs
  module N = P.N
  run : N.Circuit i j → B.Map i j
  run = H.I.eval

  readers-ok : ∀ {i} (ϕ : Fin i → Fin n) (ys : Bits i) →
    (∀ j → N.lookup zs (ϕ j) ≡ N.lookup ys j) → run (P.readers ϕ) [] ≡ just ys
  readers-ok ϕ [] eq = E.refl
  readers-ok ϕ (a ∷ ys) eq =
    cong₂ z₀ (cong (λ b → just (b ∷ [])) (eq zero))
              (readers-ok (λ j → ϕ (suc j)) ys (λ j → eq (suc j)))

  -- The x inputs are active, followed by zs. Intermediate active
  -- widths may change, but a successful step always returns zs.
  view : ∀ {i j} {U : Circuit (i + n) (j + n)} {Y : N.Circuit i j} → P.View U Y →
    (xs : Bits i) → eval U (xs ++ zs) ≡ map (_++ zs) (run Y xs)
  view (P.pass U) xs = E.trans (both (eval (Src.lift 0 U)) just xs zs)
     (E.trans (cong (λ q → z₀ q (just zs))
        (E.trans (lift-eval [] U xs) (E.sym (lift-eval zs U xs)))) (finish (run (N.Lft U) xs)))
    where
      finish : ∀ {j} (r : Maybe (Bits j)) → z₀ r (just zs) ≡ map (_++ zs) r
      finish nothing = E.refl
      finish (just _) = E.refl
  view P.read-all [] = E.trans (cong (_>>= block n n) (dup-eval n zs))
    (E.trans (β-ok zs zs) (E.sym (cong (map (_++ zs)) (readers-ok (λ i → i) zs (λ i → E.refl)))))
  view (P.serial {Y = Y} p₁ p₂) xs rewrite view p₁ xs with run Y xs
  ... | just ys = view p₂ ys
  ... | nothing = E.refl
  view (P.loop _) xs = E.refl

valid : Q.I.Valid Step
valid (plain p₁) = Q.valid p₁
valid (retained {n} {k = k} p₁ p₂ eq) = blocks k n λ xs zs →
  E.trans (Named.view zs p₁ xs) (E.trans
   (cong (map (_++ zs)) (Check.I.sound zs (W.Rule₀ n) (Check.valid zs) eq xs))
   (E.sym (Named.view zs p₂ xs)))

-- All derivations between source circuits preserve independent semantics,
-- including the change between ordinary and named-control drawings.
sound : (U V : C.Circuit i j) → Src.lift 0 U ≋ Src.lift 0 V → U ≃ V
sound U V proof xs = E.trans (E.sym (lift-eval [] U xs))
    (E.trans (Q.I.sound Step valid proof xs) (lift-eval [] V xs))

correct : (U V : C.Circuit i j) →
   ((U ≃ V) → Src.lift 0 U ≋ Src.lift 0 V) × ((Src.lift 0 U ≋ Src.lift 0 V) → U ≃ V)
correct U V = faithful U V , sound U V
