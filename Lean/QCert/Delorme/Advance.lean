import QCert.Delorme.Layer
import QCert.Delorme.Pair
import QCert.Delorme.Echo
import QCert.Delorme.Outside

/-! Add one control. The diagonal identity precedes the sign law, which
in turn precedes the two-sector completeness argument at this width. -/
noncomputable section
namespace Delorme
open scoped Real
variable {G I : Type} [Monoid G] {q : Gates I G} {a b t : I} {l : List I}

/-- The compensating phase in X cancels in the quotient. -/
theorem Gates.rx_eq_rot (f : Faithful (q.ctrl l t)) (x : ℝ) :
    q.rx l t x = rot (q.ctrl l t) x := by
  cases l with
  | nil => rfl
  | cons b l =>
    let A := q.ctrl (b :: l) t
    change q.rx (b :: l) t x = A.p (-(x/2)) * (A.p (x/2) * q.rx (b :: l) t x)
    rw [← mul_assoc, Faithful.pn f, one_mul]

namespace Gates.Rules
variable (r : q.Rules)
include r

theorem scalarFar (hl : l.Nodup) (ha : a ∉ l) (ht : t ∉ l) (ne : a ≠ t) (x : ℝ) :
    Commute (q.cz a t) ((q.ctrl l t).p x) := by
  cases l with
  | nil =>
    have h := r.ph x t
    exact ((h.mul_right (r.pc x a t ne)).mul_right h).symm
  | cons b l =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨ab, ha⟩ := (not_or.mp ∘ mt List.mem_cons.mpr) ha
    obtain ⟨tb, ht⟩ := (not_or.mp ∘ mt List.mem_cons.mpr) ht
    have h := r.farH hl hb ht tb x
    exact (h.mul_left (r.farCX hl hb ha ht ne ab tb x)).mul_left h

theorem rotationCore (good : Faithful (q.ctrl l t)) (hl : l.Nodup) (ha : a ∉ l) (ht : t ∉ l) (ne : a ≠ t) (x : ℝ) :
    q.rx (a :: l) t x =
    (q.ctrl l t).x (x/2) * wrap (q.cz a t) ((q.ctrl l t).x (-(x/2))) := by
  let U := q.ctrl l t
  let y := x/2
  have hv : Commute (U.p (y/2)) (U.x y * q.cz a t) :=
    (Faithful.pc good _ (.x y)).mul_right (r.scalarFar hl ha ht ne _).symm
  have canc := Faithful.pn good (y/2)
  rw [q.rx_echo x (wfix (r.hhId a) (r.farRx hl ht ha ne _)), rx_eq_rot good, rx_eq_rot good, r.orient ne]
  change U.p (-(y/2)) * U.x y * q.cz a t * (U.p (-(-y/2)) * U.x (-y)) * q.cz a t =
    U.x y * wrap (q.cz a t) (U.x (-y))
  rw [neg_div, neg_neg, mul_assoc (U.p _), ← mul_assoc _ (U.p _),
    mul_assoc (U.p _), ← hv.eq, ← mul_assoc, canc, one_mul, wrap]
  simp only [mul_assoc]

theorem rotation (d : Bank q l) (hl : l.Nodup) (ha : a ∉ l) (ht : t ∉ l) (ne : a ≠ t) (x : ℝ) :
    q.rx (a :: l) t x =
    (q.ctrl l t).x (x/2) * wrap (q.cz a t) ((q.ctrl l t).x (-(x/2))) :=
  r.rotationCore (d.good ht) hl ha ht ne x

theorem diagonalCore (good : Faithful (q.ctrl l t))
    (basis : ∀ x, wrap (q.h t) ((q.ctrl l t).x x) = (q.ctrl l t).z x)
    (hl : l.Nodup) (ha : a ∉ l) (ht : t ∉ l) (ne : a ≠ t) (x : ℝ) :
    (q.ctrl (a :: l) t).z x =
    (q.ctrl l a).z (x/2) * (q.ctrl l t).z (x/2) *
      wrap (q.c a t) ((q.ctrl l t).z (-(x/2))) := by
  simp only [ctrl]
  rw [r.rotationCore good hl ha ht ne, wmul (r.hhId t), wwrap (r.hhId t),
    basis, basis, cz, twice (r.hhId t), mul_assoc]

theorem diagonal (d : Bank q l) (hl : l.Nodup) (ha : a ∉ l) (ht : t ∉ l) (ne : a ≠ t) (x : ℝ) :
    (q.ctrl (a :: l) t).z x =
    (q.ctrl l a).z (x/2) * (q.ctrl l t).z (x/2) *
      wrap (q.c a t) ((q.ctrl l t).z (-(x/2))) :=
  r.diagonalCore (d.good ht) (d.basis ht) hl ha ht ne x

theorem nextBasis (hl : l.Nodup) (ha : a ∉ l) (ht : t ∉ l) (ne : a ≠ t) (x : ℝ) :
    wrap (q.h t) ((q.ctrl (a :: l) t).x x) = (q.ctrl (a :: l) t).z x := by
  rw [ctrl, wmul (r.hhId t), wfix (r.hhId t) (r.farH hl ha ht ne.symm (x/2))]

theorem nextDiag (d : Bank q l) (hl : l.Nodup) (ha : a ∉ l) (ht : t ∉ l) (ne : a ≠ t)
    (x y : ℝ) : Commute (q.z t x) ((q.ctrl (a :: l) t).z y) := by
  rw [r.diagonal d hl ha ht ne]
  exact ((r.farZZ hl ha ht ne.symm x _).mul_right (d.diag ht x _)).mul_right
    (d.raw ha ht ne _ x).symm

theorem singleCZ (ne : a ≠ t) : (q.ctrl [a] t).z π = q.cz a t := by
  rw [r.diagonal r.start (by simp) (by simp) (by simp) ne, r.controlledZ a t ne]
  rfl

end Gates.Rules
end Delorme
