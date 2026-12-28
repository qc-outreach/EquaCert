{-# OPTIONS --safe --cubical-compatible #-}

-- Unnormalised Z spiders over a commutative semiring. The label is the
-- coefficient on the all-ones branch, e.g. exp(iα) for a ZX phase α.
-- Only Z spiders and their fusion and identity rules are treated here.
open import Algebra.Bundles using (CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Pilots.Spiders (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Bool.Base using (Bool ; false ; true)
open import Data.Nat.Base using (ℕ ; suc)
open import Data.Vec.Base using ([] ; _∷_ ; replicate)
open import Circuit.Semantics.Matrices S
import Circuit.Typed.Diagram
import Circuit.Semantics.Model

module R = CommutativeSemiring S
open R using (Carrier ; 1# ; _+_ ; _*_)

weight : Carrier → Bool → Carrier
weight a false = 1#
weight a true  = a

collect : ∀ m → Mat m 1
collect m x (t ∷ []) = δ x (replicate m t)

emit : ∀ n → Carrier → Mat 1 n
emit n a (t ∷ []) y = weight a t * δ (replicate n t) y

-- Sum over t = 0,1. Both terms contribute when m = n = 0.
Z : ∀ m n → Carrier → Mat m n
Z m n a = collect m ≫ emit n a

scalar : ∀ a → Z 0 0 a [] [] R.≈ 1# + a
scalar a = R.+-cong (R.trans (R.*-identityˡ _) (R.*-identityʳ _))
                     (R.trans (R.*-identityˡ _) (R.*-identityʳ _))

-- A nonempty bundle of parallel wires retains its common bit.
repeat-δ : ∀ k s t → δ (replicate (suc k) s) (replicate (suc k) t)
                    R.≈ δ (s ∷ []) (t ∷ [])
repeat-δ 0       s     t     = R.refl
repeat-δ (suc k) false false = repeat-δ k false false
repeat-δ (suc k) true  true  = repeat-δ k true true
repeat-δ (suc k) false true  = R.refl
repeat-δ (suc k) true  false = R.refl

read-back : ∀ k n b t y → Z (suc k) n b (replicate (suc k) t) y
                         R.≈ emit n b (t ∷ []) y
read-back k n b t y = R.trans
  (congΣ 1
    {f = λ z → collect (suc k) (replicate (suc k) t) z * emit n b z y}
    {g = λ z → δ (t ∷ []) z * emit n b z y}
    λ { (s ∷ []) → R.*-cong (repeat-δ k t s) R.refl })
  (select (t ∷ []) (λ z → emit n b z y))

multiply : ∀ a b t → weight a t * weight b t R.≈ weight (a * b) t
multiply a b false = R.*-identityˡ 1#
multiply a b true = R.refl

middle : ∀ k n a b → emit (suc k) a ≫ Z (suc k) n b ∼ emit n (a * b)
middle k n a b (t ∷ []) y =
  R.trans (congΣ (suc k) (λ z → R.*-assoc w (δ x z) (f z)))
  (R.trans (leftΣ (suc k) w (λ z → δ x z * f z))
  (R.trans (R.*-cong R.refl (R.trans (select x f) (read-back k n b t y)))
  (R.trans (R.sym (R.*-assoc w (weight b t) _))
           (R.*-cong (multiply a b t) R.refl))))
  where
    w = weight a t
    x = replicate (suc k) t
    f = λ z → Z (suc k) n b z y

fusion-many : ∀ m k n a b → Z m (suc k) a ≫ Z (suc k) n b ∼ Z m n (a * b)
fusion-many m k n a b x y =
  R.trans (associate (collect m) (emit (suc k) a) (Z (suc k) n b) x y)
          (congΣ 1 (λ z → R.*-cong (R.refl {x = collect m x z}) (middle k n a b z y)))

fusion : ∀ m n a b → Z m 1 a ≫ Z 1 n b ∼ Z m n (a * b)
fusion m n = fusion-many m 0 n

closed : ∀ k a b → (Z 0 (suc k) a ≫ Z (suc k) 0 b) [] [] R.≈ 1# + a * b
closed k a b = R.trans (fusion-many 0 k 0 a b [] []) (scalar (a * b))

wire : Z 1 1 1# ∼ δ
wire (false ∷ []) y = R.trans (read-back 0 1 1# false y) (R.*-identityˡ _)
wire (true  ∷ []) y = R.trans (read-back 0 1 1# true y) (R.*-identityˡ _)

data Gate : ℕ → ℕ → Set where
  spider : ∀ m n → Carrier → Gate m n

image : ∀ {m n} → Gate m n → Mat m n
image (spider m n a) = Z m n a

open Circuit.Typed.Diagram Gate
data Laws : Rule where
  identity : Laws (box (spider 1 1 1#)) id
  fuse : ∀ m k n a b → Laws (box (spider m (suc k) a) ▷ box (spider (suc k) n b))
                            (box (spider m n (a * b)))
open Theory Laws

module I = Circuit.Semantics.Model.Interpret model Gate image
valid : I.Valid Laws
valid identity = wire
valid (fuse m k n a b) = fusion-many m k n a b

sound : ∀ {m n} {f g : Circuit m n} → f ≈ g → f I.≃ g
sound = I.sound Laws valid
