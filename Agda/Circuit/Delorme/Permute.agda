{-# OPTIONS --safe --cubical-compatible #-}

-- Moving a positive control across the others leaves the active block
-- fixed. Verify the actual adjacent-CX implementation of that permutation.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Permute (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Nat.Base using (suc)
open import Data.Bool.Base using (false ; true ; _xor_)
open import Data.Vec.Base using ([] ; _∷_)
open import Data.Product.Base using (_×_)
open import Circuit.Delorme.Language A neg half π using (Angle ; _≈θ_ ; R)
import Circuit.Delorme.Circuit A neg half π S as Code
import Circuit.Delorme.Placement A neg half π S as Place
import Circuit.Delorme.Coefficients A neg half π S as Coeff
import Circuit.Delorme.Reference A neg half π S as Ref
import Circuit.Delorme.Auxiliary as Result
import Circuit.Delorme.Ladder as Ladder
import Circuit.Control.BlockControl S as Block
import Circuit.Control.ControlledMatrix S as CM
open import Circuit.Semantics.Matrices S renaming (exchange to interchange)
open import Circuit.Semantics.Model using (Model)
open Code using (module C ; module Q)
open C using (box ; id ; _⊗_ ; _▷_)
open CommutativeSemiring S
open Block using (branch)
open CM using (lift)
private module M = Model model

σ : Code.End 2
σ = box Q.CX ▷ Place.reverse-CX 0 ▷ box Q.CX

exchange : ∀ {n} → B (suc (suc n)) → B (suc (suc n))
exchange (a ∷ b ∷ xs) = b ∷ a ∷ xs

perm : ∀ n → Mat (suc (suc n)) (suc (suc n))
perm n x y = δ (exchange x) y

-- A permutation on the input side acts by row substitution.
read-row : ∀ {n} (p : B n → B n) (f : Mat n n) →
      (λ x y → δ (p x) y) ≫ f ∼ (λ x y → f (p x) y)
read-row p f x y = select (p x) (λ i → f i y)

read-col : ∀ {n} (p : B n → B n) (g : Mat n n) → (∀ i j → g i j ≈ δ (p j) i) →
      (f : Mat n n) → f ≫ g ∼ (λ x y → f x (p y))
read-col {n} p g e f x y = trans
  (congΣ n λ i → trans (*-comm (f x i) (g i y)) (*-cong (e i y) refl))
  (select (p y) (f x))

-- The two-control block has a special entry only for the prefix 11.
private
  two : ∀ {m} → Mat m m → Mat (suc (suc m)) (suc (suc m))
  two f = branch δ (branch δ f)

  slide : ∀ {m} (f : Mat m m) x y → two f (exchange x) y ≈ two f x (exchange y)
  slide f (false ∷ false ∷ x) (false ∷ false ∷ y) = refl
  slide f (false ∷ false ∷ x) (false ∷ true ∷ y) = refl
  slide f (false ∷ false ∷ x) (true ∷ false ∷ y) = refl
  slide f (false ∷ false ∷ x) (true ∷ true ∷ y) = refl
  slide f (false ∷ true ∷ x) (false ∷ false ∷ y) = refl
  slide f (false ∷ true ∷ x) (false ∷ true ∷ y) = refl
  slide f (false ∷ true ∷ x) (true ∷ false ∷ y) = refl
  slide f (false ∷ true ∷ x) (true ∷ true ∷ y) = refl
  slide f (true ∷ false ∷ x) (false ∷ false ∷ y) = refl
  slide f (true ∷ false ∷ x) (false ∷ true ∷ y) = refl
  slide f (true ∷ false ∷ x) (true ∷ false ∷ y) = refl
  slide f (true ∷ false ∷ x) (true ∷ true ∷ y) = refl
  slide f (true ∷ true ∷ x) (false ∷ false ∷ y) = refl
  slide f (true ∷ true ∷ x) (false ∷ true ∷ y) = refl
  slide f (true ∷ true ∷ x) (true ∷ false ∷ y) = refl
  slide f (true ∷ true ∷ x) (true ∷ true ∷ y) = refl

  trivial : ∀ m → two (δ {m}) ∼ δ
  trivial m = M.trans (Block.respect M.refl Block.idle) Block.idle

perm-sym : ∀ n x y → perm n x y ≈ δ (exchange y) x
perm-sym n x y = trans (sym (trivial n (exchange x) y))
  (trans (slide δ x y) (trans (trivial n x (exchange y)) (δ-sym x (exchange y))))

row : ∀ {n} (f : Mat (suc (suc n)) (suc (suc n))) → perm n ≫ f ∼ (λ x y → f (exchange x) y)
row = read-row exchange

col : ∀ {n} (f : Mat (suc (suc n)) (suc (suc n))) → f ≫ perm n ∼ (λ x y → f x (exchange y))
col {n} = read-col exchange (perm n) (perm-sym n)

perm-commute : ∀ {m} (f : Mat m m) → perm m ≫ two f ∼ two f ≫ perm m
perm-commute {m} f x y = trans (row (two f) x y)
  (trans (slide f x y) (sym (col (two f) x y)))

private
  down up : B 2 → B 2
  down (false ∷ v) = false ∷ v
  down (true ∷ v) = true ∷ toggle v
    where
      toggle : B 1 → B 1
      toggle (b ∷ []) = (true xor b) ∷ []
  up (a ∷ b ∷ []) = (b xor a) ∷ b ∷ []

  upward : Mat 2 2
  upward i j = δ (up i) j

module With (coeff : Q.Coefficients)
            (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle)
            (data₀ : Coeff.For.Data coeff Euler)
            (half-neg : ∀ a → half (neg a) ≈θ neg (half a)) where
  module QS = Q.Semantics coeff
  module J = QS.I
  module L = Ladder.Sem A neg half π S coeff
  module K = Coeff.For coeff Euler
  private
    open Q.Coefficients coeff renaming (phase to χ)
    open K.Data data₀ using (sign)
    HX = QS.image Q.H
    W = HX ⊠ HX
    CX = QS.image Q.CX

    -- The Hadamard signs have equal squares, since χ(π)² = 1.
    squares : d * d ≈ h * h
    squares = trans (*-cong (sym sign) (sym sign))
      (trans (AC.medial *-commutativeSemigroup h (χ π) h (χ π))
       (trans (*-cong refl (K.D.Observations.period (K.Build.observations data₀))) (*-identityʳ _)))
      where import Algebra.Properties.CommutativeSemigroup as AC

    cx-row : ∀ i j → CX i j ≈ δ (down i) j
    cx-row (false ∷ i) (false ∷ j) = refl
    cx-row (false ∷ i) (true ∷ j) = refl
    cx-row (true ∷ i) (false ∷ j) = refl
    cx-row (true ∷ false ∷ []) (true ∷ false ∷ []) = refl
    cx-row (true ∷ false ∷ []) (true ∷ true ∷ []) = refl
    cx-row (true ∷ true ∷ []) (true ∷ false ∷ []) = refl
    cx-row (true ∷ true ∷ []) (true ∷ true ∷ []) = refl

    cx-col : ∀ i j → CX i j ≈ δ (down j) i
    cx-col (false ∷ i) (false ∷ j) = δ-sym i j
    cx-col (false ∷ i) (true ∷ j) = refl
    cx-col (true ∷ i) (false ∷ j) = refl
    cx-col (true ∷ false ∷ []) (true ∷ false ∷ []) = refl
    cx-col (true ∷ false ∷ []) (true ∷ true ∷ []) = refl
    cx-col (true ∷ true ∷ []) (true ∷ false ∷ []) = refl
    cx-col (true ∷ true ∷ []) (true ∷ true ∷ []) = refl

    -- Compare W CX with CX↑ W one entry at a time.
    walsh : ∀ i j → W i (down j) ≈ W (up i) j
    walsh (false ∷ false ∷ []) (false ∷ false ∷ []) = refl
    walsh (false ∷ false ∷ []) (false ∷ true ∷ []) = refl
    walsh (false ∷ false ∷ []) (true ∷ false ∷ []) = refl
    walsh (false ∷ false ∷ []) (true ∷ true ∷ []) = refl
    walsh (false ∷ true ∷ []) (false ∷ false ∷ []) = refl
    walsh (false ∷ true ∷ []) (false ∷ true ∷ []) = refl
    walsh (false ∷ true ∷ []) (true ∷ false ∷ []) = *-comm _ _
    walsh (false ∷ true ∷ []) (true ∷ true ∷ []) = sym squares
    walsh (true ∷ false ∷ []) (false ∷ false ∷ []) = refl
    walsh (true ∷ false ∷ []) (false ∷ true ∷ []) = refl
    walsh (true ∷ false ∷ []) (true ∷ false ∷ []) = refl
    walsh (true ∷ false ∷ []) (true ∷ true ∷ []) = refl
    walsh (true ∷ true ∷ []) (false ∷ false ∷ []) = refl
    walsh (true ∷ true ∷ []) (false ∷ true ∷ []) = refl
    walsh (true ∷ true ∷ []) (true ∷ false ∷ []) = squares
    walsh (true ∷ true ∷ []) (true ∷ true ∷ []) = *-comm _ _

    turn : W ≫ CX ∼ upward ≫ W
    turn i j = trans (read-col down CX cx-col W i j) (trans (walsh i j) (sym (read-row up W i j)))

    square : W ≫ W ∼ δ
    square = M.trans (M.sym (interchange HX HX HX HX))
      (M.trans (M.par (QS.checked Q.HH) (QS.checked Q.HH)) (M.tensor-id {1} {1}))

    reversed : J.eval (Place.reverse-CX 0) ∼ upward
    reversed = M.trans (M.sym (associate W CX W)) (M.trans (M.seq turn (M.refl {f = W}))
      (M.trans (associate upward W W) (M.trans (M.seq (M.refl {f = upward}) square)
                                              (M.right-unit {f = upward}))))

    route : ∀ x y → δ (down (up (down x))) y ≈ perm 0 x y
    route (false ∷ false ∷ []) y = refl
    route (false ∷ true  ∷ []) y = refl
    route (true  ∷ false ∷ []) y = refl
    route (true  ∷ true  ∷ []) y = refl

  sigma-OK : J.eval σ ∼ perm 0
  sigma-OK x y = trans (M.seq cx-row (M.seq reversed (M.refl {f = CX})) x y)
    (trans (read-row down (upward ≫ CX) x y) (trans (read-row up CX (down x) y)
      (trans (cx-row (up (down x)) y) (route x y))))

  pad-swap : ∀ n → J.eval (σ ⊗ id {n}) ∼ perm n
  pad-swap n (a ∷ b ∷ xs) (c ∷ d ∷ ys) =
    trans (*-cong (sigma-OK (a ∷ b ∷ []) (c ∷ d ∷ [])) refl)
          (split 2 n (b ∷ a ∷ xs) (c ∷ d ∷ ys))

  private
    Commutes : ∀ {m} → Mat m m → Mat m m → Set
    Commutes f g = f ≫ g ∼ g ≫ f

    product : ∀ {m} (f g h : Mat m m) →
              Commutes f h → Commutes g h → Commutes (f ≫ g) h
    product f g h p q = M.trans (associate f g h)
      (M.trans (M.seq (M.refl {f = f}) q) (M.trans (M.sym (associate f h g))
        (M.trans (M.seq p (M.refl {f = g})) (associate h f g))))

    substitute : ∀ {m} (f g h : Mat m m) → f ∼ g → Commutes g h → Commutes f h
    substitute f g h e p = M.trans (M.seq e (M.refl {f = h}))
                               (M.trans p (M.seq (M.refl {f = h}) (M.sym e)))

    -- The recursively routed suffix acts in both sectors. On the inactive
    -- sector every operation commutes with the identity.
    prefix : ∀ {m} (f g : Mat m m) → Commutes f g →
             Commutes (δ {1} ⊠ f) (branch δ g)
    prefix f g p = substitute (δ {1} ⊠ f) (branch f f) (branch δ g) (L.parallel f)
      (M.trans (Block.compose f f δ g)
      (M.trans (Block.respect (M.trans (M.right-unit {f = f}) (M.sym (M.left-unit {f = f}))) p)
               (M.sym (Block.compose δ g f f))))

  front-commute : ∀ n f → Commutes (J.eval (Place.front n)) (lift (suc n) f)
  front-commute 0 f = M.trans (M.left-unit {f = lift 1 f}) (M.sym (M.right-unit {f = lift 1 f}))
  front-commute (suc n) f =
    product (J.eval (id {1} ⊗ Place.front n)) (J.eval (σ ⊗ id {suc n})) (lift (suc (suc n)) f)
      (prefix (J.eval (Place.front n)) (lift (suc n) f) (front-commute n f))
      (substitute (J.eval (σ ⊗ id {suc n})) (perm (suc n)) (lift (suc (suc n)) f)
         (pad-swap (suc n)) (perm-commute (lift n f)))

  symmetry : ∀ n a → J.eval (Place.front n ▷ Ref.controlled (suc n) (R a)) ∼
                      J.eval (Ref.controlled (suc n) (R a) ▷ Place.front n)
  symmetry n a =
    M.trans (M.seq (M.refl {f = front}) e)
      (M.trans (front-commute n (K.Sem.eval (R a))) (M.seq (M.sym e) (M.refl {f = front})))
    where
      front = J.eval (Place.front n)
      e = Result.Theorem.Rotations.semantics A neg half π S coeff Euler data₀ half-neg (suc n) (R a)
