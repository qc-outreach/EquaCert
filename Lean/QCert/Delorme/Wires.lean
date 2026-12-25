import QCert.Control.Conjugation
import QCert.Delorme.One

/-!
Named-wire presentation of Figure 2. A list of controls is stored newest
first, so the last physical control is the head. All generators below
are interpreted in a monoid. No cancellation property is imposed.
-/
noncomputable section
namespace Delorme
open scoped Real
variable {G I : Type} [Monoid G]

export QCert.Control (wrap wmul wone twice wfix ofFix wcomm wpush wsq wwrap wswap)

structure Gates (I G : Type) where
  p : ℝ → G
  h : I → G
  z : I → ℝ → G
  c : I → I → G
  swap : I → I → G

namespace Gates
variable (q : Gates I G)
def base (t : I) : Triple G := ⟨q.p, q.z t, fun a => wrap (q.h t) (q.z t a)⟩
def cz (a t : I) := wrap (q.h t) (q.c a t)
def rot (A : Triple G) (a : ℝ) := A.p (-(a/2)) * A.x a
/-- Definition 3.9 uses the two literal lower-width rotations. -/
def rx : List I → I → ℝ → G
  | [], t, x => rot (q.base t) x
  | b :: l, t, x => rx l t (x/2) * q.h b * q.c t b * rx l t (-(x/2)) * q.c t b * q.h b

theorem rx_echo {b t : I} {l : List I} (x : ℝ)
    (fix : wrap (q.h b) (q.rx l t (-(x/2))) = q.rx l t (-(x/2))) :
    q.rx (b :: l) t x = q.rx l t (x/2) * q.cz t b * q.rx l t (-(x/2)) * q.cz t b := by
  calc
    _ = q.rx l t (x/2) * q.h b * q.c t b * wrap (q.h b) (q.rx l t (-(x/2))) * q.c t b * q.h b := by
      rw [fix, rx]
    _ = _ := by simp only [cz, wrap, mul_assoc]

def ctrl : List I → I → Triple G
  | [], t => q.base t
  | b :: l, t =>
    let g := (ctrl l b).z
    let r := q.rx (b :: l) t
    ⟨g, fun a => g (a/2) * wrap (q.h t) (r a), fun a => g (a/2) * r a⟩

/-- Only the structural wire equations used below. -/
structure Wires : Prop where
  ph : ∀ a i, Commute (q.p a) (q.h i)
  pz : ∀ a i b, Commute (q.p a) (q.z i b)
  pc : ∀ a i j, i ≠ j → Commute (q.p a) (q.c i j)
  hh : ∀ i j, i ≠ j → Commute (q.h i) (q.h j)
  hz : ∀ i j, i ≠ j → ∀ a, Commute (q.h i) (q.z j a)
  zz : ∀ i j, i ≠ j → ∀ a b, Commute (q.z i a) (q.z j b)
  ch : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Commute (q.c i j) (q.h k)
  cz : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ a, Commute (q.c i j) (q.z k a)
  cc : ∀ i j k l, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l → Commute (q.c i j) (q.c k l)
  sw : ∀ i j, i ≠ j → q.swap i j * q.swap i j = 1
  slide : ∀ i j, i ≠ j → ∀ a, wrap (q.swap i j) (q.z j a) = q.z i a
  reverse : ∀ i j, i ≠ j → wrap (q.swap i j) (q.c i j) = q.c j i

structure Rules : Prop extends q.Wires where
  pTurn : q.p (2 * π) = 1
  pAdd : ∀ a b, q.p a * q.p b = q.p (a+b)
  zTurn : ∀ t, q.z t (2 * π) = 1
  hhId : ∀ t, q.h t * q.h t = 1
  hEuler : ∀ t, q.h t = q.p (-(π/2/2)) * q.z t (π/2) * (q.base t).x (π/2) * q.z t (π/2)
  convert : ∀ t a b c,
    let A := q.base t
    let f := euler a b c
    A.x a * A.z b * A.x c = A.p f.1 * A.z f.2.1 * A.x f.2.2.1 * A.z f.2.2.2
  bg : ∀ i j, i ≠ j → q.c i j * q.c j i = q.swap i j * q.c i j
  cxPhase : ∀ i j, i ≠ j → ∀ a, wrap (q.c i j) (q.z i a) = q.z i a
  controlledZ : ∀ i j, i ≠ j → q.cz i j =
    q.z i (π/2) * q.z j (π/2) * wrap (q.c i j) (q.z j (-(π/2)))
  full : ∀ (i j : I) l t, (i :: j :: l).Nodup → t ∉ i :: j :: l →
    (q.ctrl (i :: j :: l) t).z (2 * π) = 1

end Gates
end Delorme
