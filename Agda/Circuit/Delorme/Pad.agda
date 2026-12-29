{-# OPTIONS --safe --cubical-compatible #-}

-- The expansion appends an idle target to a phase on the control
-- register. A cast changes the expression for the width, never the order
-- of the bits. In particular this is a right tensor, not a wire swap.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)

module Circuit.Delorme.Pad (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Circuit.Delorme.Language A neg half π using (Z ; P)
open import Data.Nat.Base using (ℕ ; suc)
open import Data.Nat.Properties using (+-comm)
open import Data.Bool.Base using (false ; true)
open import Data.Vec.Base using (_∷_ ; cast)
open import Data.Vec.Relation.Binary.Equality.Cast using (cast-is-id)
import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_ ; subst)
open import Circuit.Semantics.Matrices S
open import Circuit.Semantics.Model using (Model)
import Circuit.Control.BlockControl S as Block
import Circuit.Control.ControlledMatrix S as CM
import Circuit.Delorme.Circuit A neg half π S as Circuit
import Circuit.Delorme.Evaluate A neg half π S as E
open E using (module Q)
open CommutativeSemiring S using (refl ; trans ; zeroˡ)
private module M = Model model

-- Transport matrices by reading the two original basis indices.
private
  relabel : ∀ {m n} → m ≡ n → Mat m m → Mat n n
  relabel p f x y = f (cast (Eq.sym p) x) (cast (Eq.sym p) y)

  unchanged : ∀ {m} (f : Mat m m) → relabel Eq.refl f ∼ f
  unchanged f x y rewrite cast-is-id Eq.refl x | cast-is-id Eq.refl y = refl

  identity : ∀ {m n} (p : m ≡ n) → relabel p δ ∼ δ
  identity Eq.refl = unchanged δ

  padM : ∀ n → Mat n n → Mat (suc n) (suc n)
  padM n f = relabel (+-comm n 1) (f ⊠ δ {1})

  padded-id : ∀ n → padM n δ ∼ δ
  padded-id n x y =
    trans (split n 1 (cast (+-comm 1 n) x) (cast (+-comm 1 n) y))
          (identity (+-comm n 1) x y)

  -- The leading control bit is unaffected by appending an idle wire.
  block : ∀ n (f : Mat n n) →
          padM (suc n) (Block.branch δ f) ∼ Block.branch δ (padM n f)
  block n f (false ∷ x) (false ∷ y) = padded-id n x y
  block n f (false ∷ x) (true  ∷ y) = zeroˡ _
  block n f (true  ∷ x) (false ∷ y) = zeroˡ _
  block n f (true  ∷ x) (true  ∷ y) = refl

module Sem (coeff : Q.Coefficients) where
  open E.Sem coeff

  private
    transport : ∀ {m n} (p : m ≡ n) (f : Circuit.End m) →
                QS.I.eval (subst Circuit.End p f) ∼ relabel p (QS.I.eval f)
    transport Eq.refl f = M.sym (unchanged (QS.I.eval f))

    -- Z(a) is itself a controlled scalar. Thus n additional controls on
    -- Z(a), followed by an idle target, are n+1 controls on a scalar.
    phase-pad : ∀ n a → padM (suc n) (CM.lift n (eval (Z a))) ∼
                       Block.branch δ (CM.lift n (eval (P a)))
    phase-pad 0 a = M.trans (block 0 (QS.image (Q.scalar a)))
                    (Block.respect M.refl (unchanged (eval (P a))))
    phase-pad (suc n) a =
      M.trans (block (suc n) (CM.lift n (eval (Z a))))
              (Block.respect M.refl (phase-pad n a))

  padZ : ∀ n a (f : Circuit.End (suc n)) →
         QS.I.eval f ∼ CM.lift n (eval (Z a)) →
         QS.I.eval (Circuit.pad n f) ∼ Block.branch δ (CM.lift n (eval (P a)))
  padZ n a f ok =
    M.trans (transport (+-comm (suc n) 1) (f Circuit.C.⊗ Circuit.C.id {1}))
            (M.trans same (phase-pad n a))
    where
      same : padM (suc n) (QS.I.eval f) ∼ padM (suc n) (CM.lift n (eval (Z a)))
      same x y = M.par ok (M.refl {f = δ {1}})
                   (cast (+-comm 1 (suc n)) x) (cast (+-comm 1 (suc n)) y)
