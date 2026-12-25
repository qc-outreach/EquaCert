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

def wrap (c x : G) := c * x * c

section
variable {c x y : G}

theorem wmul (hc : c * c = 1) (x y : G) :
    wrap c (x * y) = wrap c x * wrap c y := by
  unfold wrap
  simp only [mul_assoc, ← mul_assoc c c, hc, one_mul]

theorem wone (hc : c * c = 1) : wrap c 1 = 1 := by rw [wrap, mul_one, hc]

theorem twice (hc : c * c = 1) (x : G) : wrap c (wrap c x) = x := by
  rw [wrap, wrap, ← mul_assoc, ← mul_assoc, hc, one_mul, mul_assoc, hc, mul_one]

theorem wfix (hc : c * c = 1) (h : Commute c x) : wrap c x = x := by
  rw [wrap, h.eq, mul_assoc, hc, mul_one]

theorem ofFix (hc : c * c = 1) (h : wrap c x = x) : Commute c x := by
  show c * x = x * c
  calc
    _ = wrap c x * c := by rw [wrap, mul_assoc (c * x), hc, mul_one]
    _ = _ := by rw [h]

theorem wcomm (hc : c * c = 1) (h : Commute x y) : Commute (wrap c x) (wrap c y) := by
  show _ * _ = _ * _
  rw [← wmul hc, ← wmul hc, h.eq]

theorem wpush (hc : c * c = 1) (h : Commute c x) (k : Commute x y) :
    Commute x (wrap c y) := by simpa only [wfix hc h] using wcomm hc k

theorem wsq (hc : c * c = 1) (hx : x * x = 1) : wrap c x * wrap c x = 1 := by
  rw [← wmul hc, hx, wone hc]

theorem wwrap (hc : c * c = 1) (x y : G) :
    wrap c (wrap x y) = wrap (wrap c x) (wrap c y) := by
  change wrap c (x * y * x) = wrap c x * wrap c y * wrap c x
  rw [wmul hc, wmul hc]

theorem wswap (h : Commute c x) (y : G) : wrap c (wrap x y) = wrap x (wrap c y) := by
  unfold wrap
  simp only [mul_assoc]
  rw [← mul_assoc c x, h.eq, mul_assoc, h.symm.eq]

end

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
