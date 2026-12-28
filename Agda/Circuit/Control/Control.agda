{-# OPTIONS --cubical-compatible --safe #-}

-- A control takes two whole endomorphisms. Respect for the model's
-- equality is a separate obligation, including at width zero.
module Circuit.Control.Control where

open import Data.Nat.Base using (ℕ ; suc)
import Circuit.Typed.Diagram as D
open import Circuit.Semantics.Model using (Model ; module Interpret)
open import Circuit.Parameterised.Substitution using (Signature ; apply ; module Translate)

record Choice (M : Model) : Set where
  open Model M
  field
    choose : ∀ {n} → Hom n n → Hom n n → Hom (suc n) (suc n)
    cong : ∀ {n} {f f′ g g′ : Hom n n} → f ≈ f′ → g ≈ g′ → choose f g ≈ choose f′ g′
    idle : ∀ {n} → choose (unit {n}) unit ≈ unit
    compose : ∀ {n} {f g h k : Hom n n} →
              choose f g ∙ choose h k ≈ choose (f ∙ h) (g ∙ k)

-- Each application adds one level of control to any existing language.
-- Iterate Extend on the new signature and rules for nested controls.
module Extend (G : Signature) (R : D.Rule G) where
  module A = D G
  module B = A.Theory R
  private variable
    m n : ℕ

  data Gate : Signature where
    base : G m n → Gate m n
    branch : A.Circuit n n → A.Circuit n n → Gate (suc n) (suc n)
  module C = D Gate

  embed : A.Circuit m n → C.Circuit m n
  embed = apply (λ g → C.box (base g))

  select : A.Circuit n n → A.Circuit n n → C.Circuit (suc n) (suc n)
  select f g = C.box (branch f g)

  control : A.Circuit n n → C.Circuit (suc n) (suc n)
  control = select A.id

  data Rules : C.Rule where
    include : ∀ {f g : A.Circuit m n} → R f g → Rules (embed f) (embed g)
    congruent : ∀ {f f′ g g′ : A.Circuit n n}
              → f B.≈ f′ → g B.≈ g′ → Rules (select f g) (select f′ g′)
    skip : Rules (control (A.id {n})) C.id
    fuse : ∀ {f g h k : A.Circuit n n}
         → Rules (select f g C.▷ select h k) (select (f A.▷ h) (g A.▷ k))

  module T = C.Theory Rules
  module Lift = Translate R Rules (λ g → C.box (base g))

  embed-proof : ∀ {f g : A.Circuit m n} → f B.≈ g → embed f T.≈ embed g
  embed-proof = Lift.derive (λ p → T.axiom (include p))

  control-cong : ∀ {f g : A.Circuit n n} → f B.≈ g → control f T.≈ control g
  control-cong p = T.axiom (congruent B.refl p)

  control-id : control (A.id {n}) T.≈ C.id
  control-id = T.axiom skip

  control-seq : (f g : A.Circuit n n) → control f C.▷ control g T.≈ control (f A.▷ g)
  control-seq f g = T.trans (T.axiom fuse) (T.axiom (congruent B.left-unit B.refl))

  module Semantics (M : Model) (image : ∀ {m n} → G m n → Model.Hom M m n)
                   (valid : Interpret.Valid M G image R) (choice : Choice M) where
    module V = Model M
    module K = Choice choice
    module J = Interpret M G image

    action : Gate m n → V.Hom m n
    action (base g) = image g
    action (branch f g) = K.choose (J.eval f) (J.eval g)

    module I = Interpret M Gate action

    agree : (f : A.Circuit m n) → I.eval (embed f) V.≈ J.eval f
    agree A.id = V.refl
    agree (A.box g) = V.refl
    agree (f A.▷ g) = V.seq (agree f) (agree g)
    agree (f A.⊗ g) = V.par (agree f) (agree g)

    check : I.Valid Rules
    check (include {f = f} {g} p) = V.trans (agree f) (V.trans (valid p) (V.sym (agree g)))
    check (congruent p q) = K.cong (J.sound R valid p) (J.sound R valid q)
    check skip = K.idle
    check fuse = K.compose

    sound : ∀ {f g : C.Circuit m n} → f T.≈ g → f I.≃ g
    sound = I.sound Rules check
