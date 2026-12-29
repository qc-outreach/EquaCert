{-# OPTIONS --safe --cubical-compatible #-}

-- The adjacent CX network used in Delorme.Circuit. Intermediate wires
-- are unrestricted and are restored, including on superpositions.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Ladder (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open CommutativeSemiring S
open import Data.Nat.Base using (ℕ ; suc)
open import Data.Bool.Base using (false ; true)
open import Data.Vec.Base using (_∷_)
import Circuit.Delorme.Circuit A neg half π S as Circuit
open Circuit using (module Q)
open import Circuit.Semantics.Matrices S
import Circuit.Control.BlockControl S as Block
open Block using (branch)

module Sem (coeff : Q.Coefficients) where
  module QS = Q.Semantics coeff
  module M = QS.V

  parallel : ∀ {n} (f : Mat n n) → (δ {1} ⊠ f) ∼ branch f f
  parallel f (false ∷ x) (false ∷ y) = *-identityˡ _
  parallel f (false ∷ x) (true  ∷ y) = zeroˡ _
  parallel f (true  ∷ x) (false ∷ y) = zeroˡ _
  parallel f (true  ∷ x) (true  ∷ y) = *-identityˡ _

  target : ∀ n → Mat (suc n) (suc n)
  target 0 = QS.X
  target (suc n) = branch (target n) (target n)

  private
    -- Conjugating a multiplexor by X on its control exchanges the branches.
    flip : ∀ n → Mat (suc n) (suc n)
    flip n = QS.X ⊠ δ {n}

    toggle : ∀ {n} → B (suc n) → B (suc n)
    toggle (false ∷ x) = true ∷ x
    toggle (true ∷ x) = false ∷ x

    entry : ∀ {n} (x y : B (suc n)) → flip n x y ≈ δ (toggle x) y
    entry (false ∷ x) (false ∷ y) = zeroˡ _
    entry (false ∷ x) (true  ∷ y) = *-identityˡ _
    entry (true  ∷ x) (false ∷ y) = *-identityˡ _
    entry (true  ∷ x) (true  ∷ y) = zeroˡ _

    exchange-bit : ∀ {n} (x y : B (suc n)) → δ (toggle x) y ≈ δ (toggle y) x
    exchange-bit (false ∷ x) (false ∷ y) = refl
    exchange-bit (false ∷ x) (true  ∷ y) = δ-sym x y
    exchange-bit (true  ∷ x) (false ∷ y) = δ-sym x y
    exchange-bit (true  ∷ x) (true  ∷ y) = refl

    row : ∀ {n} (f : Mat (suc n) (suc n)) → flip n ≫ f ∼ (λ x y → f (toggle x) y)
    row {n} f x y = trans (congΣ (suc n) λ u → *-cong (entry x u) (refl {f u y}))
                           (select (toggle x) (λ u → f u y))

    col : ∀ {n} (f : Mat (suc n) (suc n)) → f ≫ flip n ∼ (λ x y → f x (toggle y))
    col {n} f x y = trans (congΣ (suc n) λ u → trans (*-comm (f x u) (flip n u y))
                         (*-cong (trans (entry u y) (exchange-bit u y)) refl))
                        (select (toggle y) (f x))

    swap : ∀ {n} (f g : Mat n n) → flip n ≫ branch f g ≫ flip n ∼ branch g f
    swap {n} f g x y = trans (row (branch f g ≫ flip n) x y)
      (trans (col (branch f g) (toggle x) y) (swapped x y))
      where
      swapped : ∀ x y → branch f g (toggle x) (toggle y) ≈ branch g f x y
      swapped (false ∷ _) (false ∷ _) = refl
      swapped (false ∷ _) (true  ∷ _) = refl
      swapped (true  ∷ _) (false ∷ _) = refl
      swapped (true  ∷ _) (true  ∷ _) = refl

    first : ∀ n → QS.image Q.CX ⊠ δ {n} ∼ branch δ (flip n)
    first n (false ∷ x) (false ∷ y) = M.tensor-id {1} {n} x y
    first n (false ∷ x) (true  ∷ y) = zeroˡ _
    first n (true  ∷ x) (false ∷ y) = zeroˡ _
    first n (true  ∷ x) (true  ∷ y) = refl

    -- The suffix receives either parity, according to the incoming bit.
    mutual
      even odd : ∀ n → Mat (suc n) (suc n)
      even 0 = δ
      even (suc n) = branch (even n) (odd n)
      odd 0 = QS.X
      odd (suc n) = branch (odd n) (even n)

    lift-ladder : ∀ n → QS.I.eval (Circuit.ladder n) ∼ even (suc n)
    lift-ladder 0 = M.refl
    lift-ladder (suc n) =
      M.trans (M.seq (first (suc n)) (M.seq inner (first (suc n))))
      (M.trans (M.seq (M.refl {f = branch δ f}) (Block.compose e e δ f))
      (M.trans (Block.compose δ f (e ≫ δ) (e ≫ f))
               (Block.respect (M.trans M.left-unit M.right-unit) (swap (even n) (odd n)))))
      where
      e = even (suc n)
      f = flip (suc n)
      inner : δ {1} ⊠ QS.I.eval (Circuit.ladder n) ∼ branch e e
      inner = M.trans (M.par (M.refl {f = δ {1}}) (lift-ladder n)) (parallel e)

    -- Equal incoming parities cancel. Opposite parities flip only the
    -- target. Both orders are needed because the true branch swaps them.
    record PairLaws (n : ℕ) : Set where
      field
        ee : even n ≫ even n ∼ δ
        oo : odd n ≫ odd n ∼ δ
        eo : even n ≫ odd n ∼ target n
        oe : odd n ≫ even n ∼ target n

    pairs : ∀ n → PairLaws n
    pairs 0 = record
      { ee = M.left-unit ; oo = QS.XX
      ; eo = M.left-unit ; oe = M.right-unit }
    pairs (suc n) = record
      { ee = M.trans (Block.compose e o e o)
                     (M.trans (Block.respect ee oo) Block.idle)
      ; oo = M.trans (Block.compose o e o e)
                     (M.trans (Block.respect oo ee) Block.idle)
      ; eo = M.trans (Block.compose e o o e) (Block.respect eo oe)
      ; oe = M.trans (Block.compose o e e o) (Block.respect oe eo) }
      where
      open PairLaws (pairs n)
      e = even n
      o = odd n

  correct : ∀ n → QS.I.eval (Circuit.cx n) ∼ branch δ (target n)
  correct 0 = M.refl
  correct (suc n) = M.trans (M.seq (lift-ladder (suc n)) suffix)
    (M.trans (Block.compose e o e e) (Block.respect ee oe))
    where
    open PairLaws (pairs (suc n))
    e = even (suc n)
    o = odd (suc n)
    suffix : δ {1} ⊠ QS.I.eval (Circuit.ladder n) ∼ branch e e
    suffix = M.trans (M.par (M.refl {f = δ {1}}) (lift-ladder n)) (parallel e)
