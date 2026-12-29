{-# OPTIONS --safe --cubical-compatible #-}
open import Data.Bool.Base using (Bool ; true ; false)
open import Data.Nat.Base using (ℕ)
module Circuit.DyadicCNOT.Layers (κ₀ : ℕ) (aff : Bool) where

open import Data.List.Base using ([] ; _∷_)
open import Word.Base using (ε ; _•_)
open import Circuit.DyadicCNOT.Linear.Base κ₀ aff using (NZ ; e₀ ; sw ; cx)
open import Circuit.DyadicCNOT.Syntactics κ₀ aff

-- Sorting is justified twice. For soundness the atoms commute as
-- operators. For completeness they commute by a circuit derivation
-- independent of Fᵣ. Both use the same insertion proof.
module Arrange (n : ℕ) (f : NZ n → Circuit n)
  (_~_ : Circuit n → Circuit n → Set)
  (r : ∀ {a} → a ~ a)
  (s : ∀ {a b} → a ~ b → b ~ a)
  (t : ∀ {a b c} → a ~ b → b ~ c → a ~ c)
  (c : ∀ {a b i j} → a ~ b → i ~ j → (a • i) ~ (b • j))
  (assoc : ∀ {a b i} → ((a • b) • i) ~ (a • b • i))
  (unitL : ∀ {a} → (ε • a) ~ a)
  (unitR : ∀ {a} → (a • ε) ~ a)
  (swap : ∀ a b → (f a • f b) ~ (f b • f a)) where

  private variable m : ℕ

  insert-ok : ∀ a xs → emit f (place a xs) ~ (f a • emit f xs)
  insert-ok a [] = r
  insert-ok a (b ∷ xs) with precedes a b
  ... | true = r
  ... | false = t (c r (insert-ok a xs)) (t (s assoc) (t (c (swap b a) r) assoc))

  triple : ∀ a xs ys {b d i} →
    emit f xs ~ (b • emit f ys) → emit f ys ~ (d • i) →
    emit f (place a xs) ~ ((f a • b • d) • i)
  triple a xs ys p q = t (insert-ok a xs) (t (c r (t p (t (c r q) (s assoc)))) (s assoc))

  all-ok : (u : NZ m) (g : NZ m → NZ n) → ∀ xs →
     emit f (gather u g xs) ~ (cube u (λ v → f (g v)) • emit f xs)
  all-ok e₀ g xs = insert-ok (g e₀) xs
  all-ok (sw v) g xs = all-ok v (λ w → g (sw w)) xs
  all-ok (cx v) g xs = triple (g e₀) (gather v (λ w → g (sw w)) ys) ys
    (all-ok v (λ w → g (sw w)) ys)
    (all-ok v (λ w → g (cx w)) xs)
    where ys = gather v (λ w → g (cx w)) xs

  sub-ok : (u : NZ m) (g : NZ m → NZ n) → ∀ xs →
     emit f (collect u g xs) ~ (proper u (λ v → f (g v)) • emit f xs)
  sub-ok e₀ g xs = s unitL
  sub-ok (sw v) g xs = sub-ok v (λ w → g (sw w)) xs
  sub-ok (cx v) g xs = triple (g e₀) (gather v (λ w → g (sw w)) ys) ys
    (all-ok v (λ w → g (sw w)) ys)
    (sub-ok v (λ w → g (cx w)) xs)
    where ys = collect v (λ w → g (cx w)) xs

  reorder : ∀ u → layers u f ~ proper u f
  reorder u = t (sub-ok u (λ v → v) []) unitR
