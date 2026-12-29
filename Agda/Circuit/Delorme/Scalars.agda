{-# OPTIONS --safe --cubical-compatible #-}

-- Turn the scalar and phase laws into the structures used by EquaCert.
-- Raw labels remain available to halving and to the Euler conversion.
open import Circuit.Delorme.AnalyticModel using (AnalyticModel)
module Circuit.Delorme.Scalars (m : AnalyticModel) where

open import Algebra.Bundles using (CommutativeSemiring ; Monoid)
open import Data.Bool.Base using (false ; true)
open import Data.Nat.Base using (ℕ ; suc)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_ ; inj₁ ; inj₂)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality
  using (_≡_ ; refl ; cong ; cong₂ ; sym ; trans ; isEquivalence)
import Circuit.Delorme.Angles as Angles
import Circuit.Pilots.Qubit

open AnalyticModel m

private
  leftOne : ∀ a → times one a ≡ a
  leftOne a = trans (timesComm one a) (timesOne a)

  distributeʳ : ∀ a b c → times (plus b c) a ≡ plus (times b a) (times c a)
  distributeʳ a b c = trans (timesComm _ a)
    (trans (distribute a b c) (cong₂ plus (timesComm a b) (timesComm a c)))

S : CommutativeSemiring 0ℓ 0ℓ
S = record
  { Carrier = Scalar ; _≈_ = _≡_
  ; _+_ = plus ; _*_ = times ; 0# = zero ; 1# = one
  ; isCommutativeSemiring = record
    { *-comm = timesComm
    ; isSemiring = record
      { zero = (λ a → trans (timesComm zero a) (timesZero a)) , timesZero
      ; isSemiringWithoutAnnihilatingZero = record
        { *-cong = cong₂ times ; *-assoc = timesAssoc
        ; *-identity = leftOne , timesOne
        ; distrib = distribute , distributeʳ
        ; +-isCommutativeMonoid = record
          { comm = plusComm
          ; isMonoid = record
            { identity = (λ a → trans (plusComm zero a) (plusZero a)) , plusZero
            ; isSemigroup = record
              { assoc = plusAssoc
              ; isMagma = record { isEquivalence = isEquivalence ; ∙-cong = cong₂ plus }
              }
            }
          }
        }
      }
    }
  }

-- The angle setoid identifies exactly those labels having the same
-- phase. The multiplicative character transports all monoid laws.
private
  add-cong : ∀ {a b c d′} → chi a ≡ chi b → chi c ≡ chi d′ →
             chi (add a c) ≡ chi (add b d′)
  add-cong {a} {b} {c} {d′} p q =
    trans (chiAdd a c) (trans (cong₂ times p q) (sym (chiAdd b d′)))

  add-assoc : ∀ a b c → chi (add (add a b) c) ≡ chi (add a (add b c))
  add-assoc a b c =
    trans (chiAdd (add a b) c) (trans (cong₂ times (chiAdd a b) refl)
      (trans (timesAssoc (chi a) (chi b) (chi c))
        (trans (cong₂ times refl (sym (chiAdd b c))) (sym (chiAdd a (add b c))))))

  add-left : ∀ a → chi (add origin a) ≡ chi a
  add-left a = trans (chiAdd origin a) (trans (cong₂ times chiZero refl) (leftOne _))

  add-right : ∀ a → chi (add a origin) ≡ chi a
  add-right a = trans (chiAdd a origin) (trans (cong₂ times refl chiZero) (timesOne _))

A : Monoid 0ℓ 0ℓ
A = record
  { Carrier = Label ; _≈_ = λ a b → chi a ≡ chi b ; _∙_ = add ; ε = origin
  ; isMonoid = record
    { identity = add-left , add-right
    ; isSemigroup = record
      { assoc = add-assoc
      ; isMagma = record
        { isEquivalence = record { refl = refl ; sym = sym ; trans = trans }
        ; ∙-cong = add-cong
        }
      }
    }
  }

module Q = Circuit.Pilots.Qubit S A

coeff : Q.Coefficients
coeff = record
  { h = h ; d = d ; norm₀ = normTop ; norm₁ = normBottom ; cross = orthogonal
  ; phase = chi ; trivial = chiZero ; addition = chiAdd }

roots : ∀ a → times (chi a) (chi a) ≡ one → (chi a ≡ chi origin) ⊎ (chi a ≡ chi pi)
roots a eq with rootSign a in sign-bit
... | false = inj₁ (rootPos a eq sign-bit)
... | true  = inj₂ (rootNeg a eq sign-bit)

-- Compare iterated raw addition with the model's natural-number formula.
private
  turn-ok : ∀ n a → Angles.turns A neg half pi S n a ≡ turns n a
  turn-ok 0 a = sym (turnZero a)
  turn-ok (suc n) a =
    trans (cong (λ b → add b (add pi pi)) (turn-ok n a)) (sym (turnNext n a))

arith : Angles.With.Arithmetic A neg half pi S euler
arith = record
  { canonical = canonical
  ; representatives = λ {a} {b} eq → leftTurns a b , rightTurns a b ,
      trans (turn-ok (leftTurns a b) a)
        (trans (representatives a b eq) (sym (turn-ok (rightTurns a b) b)))
  }
