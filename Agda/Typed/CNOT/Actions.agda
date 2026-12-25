{-# OPTIONS --safe #-}
open import Data.Nat.Base using (ℕ)
module Typed.CNOT.Actions (n : ℕ) where

open import Typed.CNOT.Rules public hiding (n ; cancel)
open W n public
import Relation.Binary.PropositionalEquality as E

data Switch : Set where
  const : Switch
  var′ : Fin n → Switch

gate : Switch → Circuit 1 1
gate const = x
gate (var′ i) = flip i

double : ∀ i → gate i ▷ gate i ≈ id
double const = xx
double (var′ i) = axiom (twoR i)

disjoint : ∀ i j → gate i ▷ gate j ≈ gate j ▷ gate i
disjoint const const = refl
disjoint const (var′ i) = sym (fiveX i)
disjoint (var′ i) const = fiveX i
disjoint (var′ i) (var′ j) = axiom (fiveR i j)

target : ∀ i → w ⊗ gate i ▷ c ≈ c ▷ w ⊗ gate i
target const = fiveXX
target (var′ i) = axiom (fiveC i)

control : ∀ i → (gate i ⊗ w) ▷ c ▷ (gate i ⊗ w) ≈ c ▷ w ⊗ gate i
control const = eightX
control (var′ i) = axiom (eightR i)

spread : ∀ i → gate i ⊗ w ▷ c ≈ c ▷ gate i ⊗ gate i
spread i = seq refl (sym right-unit ◆ seq refl (sym cancel)) ◆
           seq refl (sym assoc) ◆ sym assoc ◆ seq (control i) refl ◆ assoc ◆ seq refl zag
  where
    cancel : (gate i ⊗ w) ▷ (gate i ⊗ w) ≈ id
    cancel = sym interchange ◆ par (double i) left-unit ◆ tensor-id

-- Compose the selected operations, in coordinate order.
act : (Fin i → Switch) → Bits i → Circuit 1 1
act f [] = id
act f (false ∷ v) = act (λ j → f (suc j)) v
act f (true ∷ v) = gate (f zero) ▷ act (λ j → f (suc j)) v

wire : ∀ {i} → (Fin i → Fin n) → Fin (suc i) → Switch
wire {zero} f zero = const
wire {suc i} f zero = var′ (f zero)
wire {suc i} f (suc j) = wire (λ k → f (suc k)) j

add : A n → Circuit 1 1
add = act (wire (λ i → i))

emit : A n → Circuit 0 1
emit v = o ▷ add v
guard : A n → Circuit 0 0
guard v = emit v ▷ u

pass : (f : Fin i → Switch) (v : Bits i) (b : Switch) → act f v ▷ gate b ≈ gate b ▷ act f v
pass f [] b = left-unit ◆ sym right-unit
pass f (false ∷ v) b = pass (λ j → f (suc j)) v b
pass f (true ∷ v) b = assoc ◆ seq refl (pass (λ j → f (suc j)) v b) ◆ slide (disjoint (f zero) b) ◆ sym assoc ◆ assoc

act-add : (f : Fin i → Switch) (v r : Bits i) → act f v ▷ act f r ≈ act f (v ⊞ r)
act-add f [] [] = left-unit
act-add f (false ∷ v) (false ∷ r) = act-add (λ j → f (suc j)) v r
act-add f (false ∷ v) (true ∷ r) = slide (pass (λ j → f (suc j)) v (f zero)) ◆ seq refl (act-add (λ j → f (suc j)) v r)
act-add f (true ∷ v) (false ∷ r) = assoc ◆ seq refl (act-add (λ j → f (suc j)) v r)
act-add f (true ∷ v) (true ∷ r) = assoc ◆ seq refl (slide (pass (λ j → f (suc j)) v (f zero)))
                    ◆ del (double (f zero)) ◆ act-add (λ j → f (suc j)) v r

act-target : (f : Fin i → Switch) (v : Bits i) → w ⊗ act f v ▷ c ≈ c ▷ w ⊗ act f v
act-target f [] = seq tensor-id refl ◆ left-unit ◆ sym right-unit ◆ seq refl (sym tensor-id)
act-target f (false ∷ v) = act-target (λ j → f (suc j)) v
act-target f (true ∷ v) = seq (par (sym left-unit) refl ◆ interchange) refl ◆ assoc
  ◆ seq refl (act-target (λ j → f (suc j)) v) ◆ slide (target (f zero))
  ◆ seq refl (sym interchange ◆ par left-unit refl)

act-spread : (f : Fin i → Switch) (v : Bits i) → act f v ⊗ w ▷ c ≈ c ▷ act f v ⊗ act f v
act-spread f [] = seq tensor-id refl ◆ left-unit ◆ sym right-unit ◆ seq refl (sym tensor-id)
act-spread f (false ∷ v) = act-spread (λ j → f (suc j)) v
act-spread f (true ∷ v) = seq (par refl (sym left-unit) ◆ interchange) refl ◆ assoc
  ◆ seq refl (act-spread (λ j → f (suc j)) v) ◆ slide (spread (f zero))
  ◆ seq refl (sym interchange)

fuse : (v r : A n) → add v ▷ add r ≈ add (v ⊞ r)
fuse = act-add (wire (λ i → i))

k0 : ∀ {i} (f : Fin i → Fin n) → act (wire f) (K {i} false) ≈ id
k0 {zero} f = refl
k0 {suc i} f = k0 (λ j → f (suc j))

k1 : ∀ {i} (f : Fin i → Fin n) → act (wire f) (K {i} true) ≈ x
k1 {zero} f = right-unit
k1 {suc i} f = k1 (λ j → f (suc j))

e0 : emit (K false) ≈ o
e0 = seq refl (k0 (λ i → i)) ◆ right-unit
e1 : emit (K true) ≈ p
e1 = seq refl (k1 (λ i → i)) ◆ assoc ◆ seq refl xx ◆ right-unit

g0 : guard (K false) ≈ id
g0 = seq e0 refl ◆ ou
g1 : guard (K true) ≈ z
g1 = seq e1 refl

emit-add : ∀ v r → emit v ▷ add r ≈ emit (v ⊞ r)
emit-add v r = assoc ◆ seq refl (fuse v r)

out : ∀ v → (emit v ⊗ w) ▷ c ≈ emit v ⊗ add v
out v = seq (par refl (sym left-unit) ◆ interchange) refl ◆ assoc
    ◆ seq refl (act-spread (wire (λ i → i)) v)
    ◆ push (axiom sevenP) ◆ sym interchange ◆ par refl left-unit

xor-gate : ∀ v r → (emit v ⊗ emit r) ▷ c ≈ emit v ⊗ emit (r ⊞ v)
xor-gate v r = seq (sym zag) refl ◆ assoc ◆ seq refl (out v)
    ◆ sym interchange ◆ par left-unit (emit-add r v)
