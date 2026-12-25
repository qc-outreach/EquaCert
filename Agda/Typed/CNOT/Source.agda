{-# OPTIONS --safe #-}
module Typed.CNOT.Source where

open import Typed.CNOT.Affine public
open import Data.Maybe.Base public using (just ; nothing)
import Typed.Model as M
import Typed.Partial
import Typed.Diagram
import Typed.CNOT.Rules as R
import Typed.Substitution as Sub

data Op : ℕ → ℕ → Set where
  prep : Op 0 1
  assertion : Op 1 0
  cx swap : Op 2 2

module B = Typed.Partial.B
module C = Typed.Diagram Op

apply : Op m n → B.Map m n
apply prep [] = just (true ∷ [])
apply assertion (true ∷ []) = just []
apply assertion (false ∷ []) = nothing
apply cx (v ∷ r ∷ []) = just (v ∷ (r xor v) ∷ [])
apply swap (v ∷ r ∷ []) = just (r ∷ v ∷ [])

module I = M.Interpret B.model Op apply
open I public using (eval ; _≃_)

inContext : ∀ {n} → Sub.Sub Op (R.Gate n)
inContext {n} prep = R.W.p n
inContext {n} assertion = R.W.t n
inContext {n} cx = R.W.c n
inContext {n} swap = R.W.s n

lift : ∀ n → C.Circuit i j → R.W.Circuit n i j
lift n = Sub.apply (inContext {n})

choose : ∀ {i} {v r : Bits i} → just v ≡ just r → v ≡ r
choose refl = refl

sequence : (F : C.Circuit i j) (G′ : C.Circuit j k) (v : Bits i) (z : Bits k)
   → eval (F C.▷ G′) v ≡ just z →
       Σ (Bits j) (λ t → (eval F v ≡ just t) × (eval G′ t ≡ just z))
sequence F G′ v z e with eval F v in fact
... | just t = t , refl , e
... | nothing = ⊥-elim' e
  where
    ⊥-elim' : ∀ {ℓ} {A : Set ℓ} → nothing ≡ just z → A
    ⊥-elim' ()

open import Data.Vec.Base using (_++_)

parallel : (F : C.Circuit i j) (G′ : C.Circuit k l) (v : Bits i) (r : Bits k) (z : Bits (j + l))
   → eval (F C.⊗ G′) (v ++ r) ≡ just z →
       Σ (Bits j) (λ y → Σ (Bits l) (λ u →
         (eval F v ≡ just y) × (eval G′ r ≡ just u) × (y ++ u ≡ z)))
parallel F G′ v r z e rewrite B.first v r | B.second v r with eval F v | eval G′ r
... | just y | just u = y , u , refl , refl , choose e
... | nothing | _ = absurd e
  where
    absurd : ∀ {A : Set} → nothing ≡ just z → A
    absurd ()
... | just _ | nothing = absurd e
  where
    absurd : ∀ {A : Set} → nothing ≡ just z → A
    absurd ()

both-ok : (F : C.Circuit i j) (G′ : C.Circuit k l) (v : Bits i) (r : Bits k)
      {y : Bits j} {u : Bits l} → eval F v ≡ just y → eval G′ r ≡ just u
      → eval (F C.⊗ G′) (v ++ r) ≡ just (y ++ u)
both-ok F G′ v r eq eq′ rewrite B.first v r | B.second v r | eq | eq′ = refl
