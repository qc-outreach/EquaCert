{-# OPTIONS --safe --cubical-compatible #-}

-- Changing basis on the last wire. The preceding wires are arbitrary,
-- including the intermediate wires of the first-to-last CX.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Target (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Circuit.Delorme.Language A neg half π
open import Data.Product.Base using (_×_)
open import Data.Nat.Base using (suc)
import Circuit.Delorme.Circuit A neg half π S as Code
import Circuit.Delorme.Coefficients A neg half π S as Coeff
import Circuit.Delorme.Compiler A neg half π S as Compiler
import Circuit.Control.BlockControl S as Block
import Circuit.Control.ControlledMatrix S as CM
open import Circuit.Semantics.Matrices S
open Code using (module C ; module Q ; End ; compile)
open C using (_▷_ ; _⊗_ ; id ; box)
open Block using (branch)
open CM using (lift)

last : ∀ n → End (suc n)
last 0 = box Q.H
last (suc n) = id {1} ⊗ last n

cz : ∀ n → End (suc (suc n))
cz n = last (suc n) ▷ Code.cx n ▷ last (suc n)

module With (coeff : Q.Coefficients)
            (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle)
            (data₀ : Coeff.For.Data coeff Euler) where
  module Check = Compiler.With coeff Euler data₀
  open Check using (module M ; module J ; module L ; module K ; correct)
  open K.Sem using (eval)

  -- Repeat f in every sector, unlike lift n f which has a single
  -- active block. These matrices never mix the preceding wires.
  every : ∀ n → Mat 1 1 → Mat (suc n) (suc n)
  every 0 f = f
  every (suc n) f = branch (every n f) (every n f)

  private
    chain : ∀ {n} (f g h k : Mat n n) →
            branch f g ≫ branch h k ≫ branch f g ∼ branch (f ≫ h ≫ f) (g ≫ k ≫ g)
    chain f g h k = M.trans (M.seq (M.refl {f = branch f g}) (Block.compose h k f g))
                            (Block.compose f g (h ≫ f) (k ≫ g))

    twice : ∀ n f → f ≫ f ∼ δ → every n f ≫ every n f ∼ δ
    twice 0 f ff = ff
    twice (suc n) f ff = M.trans (Block.compose e e e e)
      (M.trans (Block.respect ih ih) Block.idle)
      where
        e = every n f
        ih = twice n f ff

    -- The inactive sectors cancel because the surrounding operator is
    -- an involution. In the active sector conjugate the target directly.
    conjugate : ∀ n f → f ≫ f ∼ δ → ∀ g →
                every n f ≫ lift n g ≫ every n f ∼ lift n (f ≫ g ≫ f)
    conjugate 0 f ff g = M.refl
    conjugate (suc n) f ff g =
      M.trans (chain e e δ (lift n g))
        (Block.respect (M.trans (M.seq (M.refl {f = e}) (M.left-unit {f = e})) (twice n f ff))
                       (conjugate n f ff g))
      where e = every n f

    H = K.D.H

    hadamard : ∀ n → J.eval (last n) ∼ every n H
    hadamard 0 = M.refl
    hadamard (suc n) = M.trans (M.par (M.refl {f = δ {1}}) (hadamard n))
                               (L.parallel (every n H))

    change : ∀ n u v → H ≫ eval u ≫ H ∼ eval v →
             J.eval (last n ▷ compile n u ▷ last n) ∼ J.eval (compile n v)
    change n u v eq = M.trans (M.seq h (M.seq (correct n u) h))
      (M.trans (conjugate n H K.D.HH (eval u))
        (M.trans (CM.preserve n {H ≫ eval u ≫ H} {eval v} eq) (M.sym (correct n v))))
      where h = hadamard n

  HH : ∀ n → J.eval (last n ▷ last n) ∼ δ
  HH n = M.trans (M.seq (hadamard n) (hadamard n)) (twice n H K.D.HH)

  swap : ∀ n a → J.eval (last n ▷ compile n (X a) ▷ last n) ∼ J.eval (compile n (Z a))
  swap n a = change n (X a) (Z a) (K.T.H.twice (eval (Z a)))

  fix : ∀ n a → J.eval (last n ▷ compile n (P a) ▷ last n) ∼ J.eval (compile n (P a))
  fix n a = change n (P a) (P a) (K.T.H.fixed {eval (P a)}
    (K.T.Alg.central (λ g i j → CommutativeSemiring.*-identityˡ S (g i j))
                     H (K.Sem.QS.image (Q.scalar a))))

  private
    -- On the first control's true branch, conjugating the unconditional
    -- target X by H yields an unconditional target Z.
    turn : ∀ n → every n H ≫ L.target n ≫ every n H ∼ every n (eval (Z π))
    turn 0 = M.trans (K.T.H.cong {K.Sem.QS.X} {eval (X π)}
                       (M.sym (K.D.pauli Check.H.observations)))
                     (K.T.H.twice (eval (Z π)))
    turn (suc n) = M.trans (chain h h (L.target n) (L.target n))
                           (Block.respect (turn n) (turn n))
      where h = every n H

  cz-ok : ∀ n → J.eval (cz n) ∼ branch δ (every n (eval (Z π)))
  cz-ok n = M.trans (M.seq hh (M.seq (L.correct n) hh))
    (M.trans (chain h h δ (L.target n)) (Block.respect
      (M.trans (M.seq (M.refl {f = h}) (M.left-unit {f = h})) (twice n H K.D.HH))
      (turn n)))
    where
      hh = hadamard (suc n)
      h = every n H

  private
    zz : eval (Z π) ≫ eval (Z π) ∼ δ
    zz = K.T.sound (K.Data.conditions data₀)
      (B₀.trans (B₀.axiom (B₀.z+ π π)) (B₀.trans (B₀.axiom (B₀.zθ (K.Data.period data₀)))
                                                (B₀.axiom B₀.z₀)))
      where module B₀ = K.B

    -- Inactive controls see two copies of Z, so the echo is unchanged
    -- when the two outer operators also test all the shared controls.
    active : ∀ n g → every n (eval (Z π)) ≫ lift n g ≫ every n (eval (Z π)) ∼
                      lift n (eval (Z π)) ≫ lift n g ≫ lift n (eval (Z π))
    active n g = M.trans (conjugate n f zz g)
      (M.sym (M.trans (M.seq (M.refl {f = lift n f}) (CM.compose n g f))
                       (CM.compose n f (g ≫ f))))
      where f = eval (Z π)

  echo : ∀ n t →
    J.eval (cz n ▷ (id {1} ⊗ compile n (X t)) ▷ cz n) ∼
    J.eval (compile (suc n) (Z π) ▷ (id {1} ⊗ compile n (X t)) ▷ compile (suc n) (Z π))
  echo n t =
    M.trans (M.seq (cz-ok n) (M.seq middle (cz-ok n)))
    (M.trans (chain δ (every n f) r r)
    (M.trans (Block.respect (M.refl {f = δ ≫ r ≫ δ}) (active n g))
    (M.sym (M.trans (M.seq z-ok (M.seq middle z-ok)) (chain δ (lift n f) r r)))))
    where
      f = eval (Z π)
      g = eval (X t)
      r = lift n g
      z-ok = correct (suc n) (Z π)
      middle : J.eval (id {1} ⊗ compile n (X t)) ∼ branch r r
      middle = M.trans (M.par (M.refl {f = δ {1}}) (correct n (X t))) (L.parallel r)
