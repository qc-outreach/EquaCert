{-# OPTIONS --safe --without-K #-}

-- A presentation-independent variant of Examples.Groups.Qubit-Clifford.Engine.
-- Each instruction takes an offset and a previously proved equation. In
-- particular, the interpreter cannot access any omitted Clifford equation.
module Typed.Makary.Replay where

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List ; [] ; _∷_ ; _++_ ; take ; drop ; length)
open import Data.List.Properties using (take++drop≡id)
open import Data.Bool.Base using (Bool ; true ; false)
open import Data.Maybe.Base using (Maybe ; just ; nothing)
import Relation.Binary.PropositionalEquality as E
open E using (_≡_)
open import Word.Base using (WRel ; Word ; _•_)
import Presentation.Base as P
import Presentation.Properties as Q

module Check {X : Set} (R : WRel X) where
  open P R
  open Q R using (to-list ; from-list ; lemma-ft ; fl-homo)

  record Law : Set where
    constructor law
    field
      src dst : List X
      valid : from-list src ≈ from-list dst
  open Law public

  pack : ∀ {u v} → u ≈ v → Law
  pack {u} {v} p = law (to-list u) (to-list v)
    (trans lemma-ft (trans p (sym lemma-ft)))

  rev : Law → Law
  rev (law x y p) = law y x (sym p)

  data Step : Set where
    at : ℕ → Law → Step

  module Run (eq : List X → List X → Bool)
             (yes : ∀ xs ys → eq xs ys ≡ true → xs ≡ ys) where
    step : ℕ → Law → List X → List X
    step i p xs = take i xs ++ dst p ++ drop (length (src p)) (drop i xs)

    ok : ℕ → Law → List X → Bool
    ok i p xs = eq (take (length (src p)) (drop i xs)) (src p)

    run : List Step → List X → Maybe (List X)
    run [] xs = just xs
    run (at i p ∷ rest) xs with ok i p xs
    ... | true = run rest (step i p xs)
    ... | false = nothing

    cut : ∀ i xs → from-list xs ≈ from-list (take i xs) • from-list (drop i xs)
    cut i xs = trans (refl' (E.cong from-list (E.sym (take++drop≡id i xs))))
                     (fl-homo (take i xs) (drop i xs))

    single : ∀ i p xs → ok i p xs ≡ true → from-list xs ≈ from-list (step i p xs)
    single i p xs h = trans (cut i xs)
      (trans (cong refl (trans (cut m ys)
        (trans (cong (trans (refl' (E.cong from-list (yes _ _ h))) (valid p)) refl)
               (sym (fl-homo (dst p) (drop m ys))))))
        (sym (fl-homo (take i xs) (dst p ++ drop m ys))))
      where
      m = length (src p)
      ys = drop i xs

    replay : ∀ ss xs ys → run ss xs ≡ just ys → from-list xs ≈ from-list ys
    replay [] xs ys E.refl = refl
    replay (at i p ∷ rest) xs ys h with ok i p xs in c
    ... | true = trans (single i p xs c) (replay rest (step i p xs) ys h)
    ... | false = absurd h
      where
      absurd : nothing ≡ just ys → from-list xs ≈ from-list ys
      absurd ()

    prove : (x y : Word X) (steps : List Step) →
             run steps (to-list x) ≡ just (to-list y) → x ≈ y
    prove x y steps h = trans (sym lemma-ft)
      (trans (replay steps (to-list x) (to-list y) h) lemma-ft)

module Map {X : Set} {A B : WRel X}
    (lift : ∀ {x y} → A x y → P._≈_ B x y) where
  map : ∀ {x y} → P._≈_ A x y → P._≈_ B x y
  map (P.axiom h) = lift h
  map P.refl = P.refl
  map (P.sym h) = P.sym (map h)
  map (P.cong p q) = P.cong (map p) (map q)
  map (P.trans p q) = P.trans (map p) (map q)
  map P.assoc = P.assoc
  map P.left-unit = P.left-unit
  map P.right-unit = P.right-unit
