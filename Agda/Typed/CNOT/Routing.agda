{-# OPTIONS --safe #-}
module Typed.CNOT.Routing where

open import Typed.CNOT.Rules public
open import Typed.CNOT.Source public using (module B)
open import Data.Maybe.Base public using (Maybe ; just ; nothing ; _>>=_ ; zipWith ; map)
open import Data.Vec.Base public using (Vec ; [] ; _∷_ ; _++_ ; take ; drop ; splitAt)
import Relation.Binary.PropositionalEquality as E

block : ∀ i j → B.Map (i + j) (j + i)
block i j xs = just (drop i xs ++ take i xs)
switch : ∀ a b c d → B.Map ((a + b) + (c + d)) ((a + c) + (b + d))
switch a b c d xs = just ((take a (take (a + b) xs) ++ take c (drop (a + b) xs)) ++
                          (drop a (take (a + b) xs) ++ drop c (drop (a + b) xs)))

β-ok : (x : Bits i) (y : Bits j) → block i j (x ++ y) ≡ just (y ++ x)
β-ok x y rewrite B.first x y | B.second x y = E.refl

sw-ok : (x : Bits i) (y : Bits j) (u : Bits k) (v : Bits l) →
     switch i j k l ((x ++ y) ++ (u ++ v)) ≡ just ((x ++ u) ++ (y ++ v))
sw-ok x y u v rewrite B.first (x ++ y) (u ++ v) | B.second (x ++ y) (u ++ v)
  | B.first x y | B.second x y | B.first u v | B.second u v = E.refl

both : (F : B.Map i j) (G′ : B.Map k l) (x : Bits i) (y : Bits k) →
   B.both F G′ (x ++ y) ≡ zipWith _++_ (F x) (G′ y)
both F G′ x y rewrite B.first x y | B.second x y = E.refl

-- Interpret the repeated two-port diagram by recursion on its input.
-- in B.Map both legs have already been concatenated.
gather : ∀ i j → Maybe (Bits (i + i)) → Maybe (Bits (j + j)) → Maybe (Bits ((i + j) + (i + j)))
gather i j x y = zipWith _++_ x y >>= switch i i j j

blocks : ∀ (i j : ℕ) {P : Bits (i + j) → Set} → ((x : Bits i) (y : Bits j) → P (x ++ y)) →
   ∀ xy → P xy
blocks i j f xy with splitAt i xy
... | x , y , E.refl = f x y

g-cons : ∀ i j (x : Maybe (Bits 2)) (y : Maybe (Bits (i + i))) (z : Maybe (Bits (j + j))) →
          gather 1 (i + j) x (gather i j y z) ≡ gather (suc i) j (gather 1 i x y) z
g-cons i j nothing _ _ = E.refl
g-cons i j (just _) nothing _ = E.refl
g-cons i j (just (a ∷ b ∷ [])) (just y) nothing with gather 1 i (just (a ∷ b ∷ [])) (just y)
... | just _ = E.refl
... | nothing = E.refl
g-cons i j (just (a ∷ b ∷ [])) (just y) (just z) =
  blocks i i (λ p q → blocks j j (helper p q) z) y
 where
  helper : ∀ (p q : Bits i) (u v : Bits j) →
    gather 1 (i + j) (just (a ∷ b ∷ [])) (gather i j (just (p ++ q)) (just (u ++ v))) ≡
    gather (suc i) j (gather 1 i (just (a ∷ b ∷ [])) (just (p ++ q))) (just (u ++ v))
  helper p q u v =
    E.trans (cong (gather 1 (i + j) (just (a ∷ b ∷ []))) (sw-ok p q u v))
     (E.trans (sw-ok (a ∷ []) (b ∷ []) (p ++ u) (q ++ v))
     (E.sym (E.trans (cong (λ w → gather (suc i) j w (just (u ++ v))) (sw-ok (a ∷ []) (b ∷ []) p q))
        (sw-ok (a ∷ p) (b ∷ q) u v))))

flip-gather : ∀ i (x : Maybe (Bits 2)) (y : Maybe (Bits (i + i))) →
      (gather 1 i x y >>= block (suc i) (suc i)) ≡
      gather 1 i (x >>= block 1 1) (y >>= block i i)
flip-gather i nothing _ = E.refl
flip-gather i (just (a ∷ b ∷ [])) nothing = E.refl
flip-gather i (just (a ∷ b ∷ [])) (just y) with splitAt i y
... | p , q , E.refl =
  E.trans (β-ok (a ∷ p) (b ∷ q)) (E.sym (sw-ok (b ∷ []) (a ∷ []) q p))

flip-m : (x : Maybe (Bits i)) (y : Maybe (Bits j)) →
  (zipWith _++_ x y >>= block i j) ≡ zipWith _++_ y x
flip-m nothing nothing = E.refl
flip-m nothing (just _) = E.refl
flip-m (just x) nothing = E.refl
flip-m (just x) (just y) = β-ok x y

z₀ : Maybe (Bits i) → Maybe (Bits j) → Maybe (Bits (i + j))
z₀ = zipWith _++_

sw-m : (x : Maybe (Bits i)) (y : Maybe (Bits j)) (t : Maybe (Bits k)) (v : Maybe (Bits l)) →
    (z₀ (z₀ x y) (z₀ t v) >>= switch i j k l) ≡ z₀ (z₀ x t) (z₀ y v)
sw-m nothing y t v = E.refl
sw-m (just _) nothing nothing v = E.refl
sw-m (just _) nothing (just _) v = E.refl
sw-m (just _) (just _) nothing v = E.refl
sw-m (just _) (just _) (just _) nothing = E.refl
sw-m (just x) (just y) (just t) (just v) = sw-ok x y t v

private variable o′ p′ : ℕ
both-four : (F : B.Map i m) (H : B.Map j n) (J : B.Map k o′) (K′ : B.Map l p′)
            (x : Bits i) (y : Bits j) (u : Bits k) (v : Bits l) →
     B.both (B.both F H) (B.both J K′) ((x ++ y) ++ (u ++ v)) ≡
          z₀ (z₀ (F x) (H y)) (z₀ (J u) (K′ v))
both-four F H J K′ x y u v = E.trans (both (B.both F H) (B.both J K′) (x ++ y) (u ++ v))
           (cong₂ z₀ (both F H x y) (both J K′ u v))

unroute : ∀ a b c d (xs : Bits ((a + b) + (c + d))) →
  (switch a b c d xs >>= switch a c b d) ≡ just xs
unroute a b c d = blocks (a + b) (c + d) λ p →
  blocks c d λ u v → helper p u v
  where
    helper : ∀ (p : Bits (a + b)) (u : Bits c) (v : Bits d) →
         (switch a b c d (p ++ (u ++ v)) >>= switch a c b d) ≡ just (p ++ (u ++ v))
    helper = blocks a b λ x y u v →
       E.trans (cong (_>>= switch a c b d) (sw-ok x y u v)) (sw-ok x u y v)
