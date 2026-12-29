import QCert.Delorme.Advance
import QCert.Delorme.Triangle

/-! The sign law and the two-sector argument in the original theory. -/
noncomputable section
namespace Delorme
open scoped Real
variable {G I : Type} [Monoid G] {q : Gates I G} {a b t : I} {l : List I}

namespace Gates.Rules

private theorem sqComm {v w : G} (h : Commute v w) :
    v * w * (v * w) = v * v * (w * w) := by
  rw [← mul_assoc, mul_assoc v w, h.symm.eq, ← mul_assoc, mul_assoc]

variable (r : q.Rules)
include r

theorem turnOne (ne : a ≠ t) : (q.ctrl [a] t).z (2 * π) = 1 := by
  have v := r.csq ne
  have c := r.czsq ne
  let s := π / 2
  have k := wpush v (ofFix v (r.cxPhase _ _ ne s)) (r.zz _ _ ne s (-s))
  have p := k.mul_left (r.parity0 ne (-s) s).symm
  have za (i : I) (x : ℝ) : q.z i x * q.z i x = q.z i (x+x) :=
    Faithful.za (r.baseOK i) x x
  rw [r.controlledZ a t ne, sqComm p, sqComm (r.zz _ _ ne s s), ← wmul v,
      za, za, za, show -s + -s = -π by dsimp [s]; ring, show s+s = π by exact add_halves π] at c
  rw [r.diagonal r.start (by simp) (by simp) (by simp) ne, mul_div_cancel_left₀ _ (by norm_num)]
  exact c

theorem sign (d : Bank q l) (hl : l.Nodup) (ha : a ∉ l) (ht : t ∉ l) (ne : a ≠ t) :
    (q.ctrl l a).z π * wrap (q.c a t) ((q.ctrl l t).z π) = (q.ctrl l t).z π := by
  have full : (q.ctrl (a :: l) t).z (2 * π) = 1 := by
    cases l with
    | nil => exact r.turnOne ne
    | cons b l =>
      exact r.full a b l t (List.nodup_cons.mpr ⟨ha, hl⟩)
        (by simp only [List.mem_cons, not_or]; exact ⟨ne.symm, by simpa only [List.mem_cons, not_or] using ht⟩)
  have neg := Faithful.zs (d.good ht) (show cis (-π) = cis π by simp [cis_neg])
  rw [r.diagonal d hl ha ht ne, mul_div_cancel_left₀ _ (by norm_num), neg,
    (d.plain ha ht ne π π).eq, mul_assoc] at full
  have h := congrArg ((q.ctrl l t).z π * ·) full
  dsimp only at h
  rwa [← mul_assoc, Faithful.zi (d.good ht), one_mul, mul_one] at h

theorem guardComm (d : Bank q l) (hl : l.Nodup) (ha : a ∉ l) (ht : t ∉ l) (ne : a ≠ t)
    {u m} (w : Word (q.ctrl l t) u m) (x : ℝ) : Commute ((q.ctrl l a).z x) u := by
  have step (y : ℝ) := d.plain ha ht ne x y
  have hx (y : ℝ) : Commute ((q.ctrl l a).z x) ((q.ctrl l t).x y) := by
    have e := wpush (r.hhId t) (r.farH hl ha ht ne.symm x) (step y)
    rwa [← d.basis ht, twice (r.hhId t)] at e
  induction w with
  | unit => exact Commute.one_right _
  | mul _ _ i j => exact i.mul_right j
  | z y => exact step y
  | x y => exact hx y
  | p y =>
    rw [show (q.ctrl l t).p y = (q.ctrl l a).p y by cases l <;> rfl]
    exact (Faithful.pc (d.good ha) y (.z x)).symm

theorem slice (d : Bank q l) (hl : l.Nodup) (ha : a ∉ l) (ht : t ∉ l) (ne : a ≠ t) :
    PairRules (q.ctrl l t) (parity (q.ctrl l t) (q.c a t)) (q.ctrl l a).z where
  plain := d.good ht
  parity := parityFaithful (r.csq ne) (d.good ht)
  gZero := Faithful.z0 (d.good ha)
  gAdd := Faithful.za (d.good ha)
  gSame := Faithful.zs (d.good ha)
  gu := r.guardComm d hl ha ht ne
  gv := by
    intro v m w y
    have e := wpush (r.csq ne) (d.guards ha ht ne y)
      (r.guardComm d hl ha ht ne (unParity (r.csq ne) w) y)
    rwa [twice (r.csq ne)] at e
  vp := fun x => wfix (r.csq ne) (d.old ha ht ne x)
  vx := fun x => wfix (r.csq ne) (d.axis ha ht ne x)
  zz := d.par ha ht ne
  sign := r.sign d hl ha ht ne

theorem ordered (d : Bank q l) (hl : l.Nodup) (ha : a ∉ l) (ht : t ∉ l) (ne : a ≠ t) :
    q.ctrl (a :: l) t = lifted (q.ctrl l t) (parity (q.ctrl l t) (q.c a t)) (q.ctrl l a).z := by
  have p := r.slice d hl ha ht ne
  have changeEcho := EchoProof.echo p (pair p) (r.csq ne) (fun _ => rfl)
    (d.axis ha ht ne) (d.guards ha ht ne) (r.farZ hl ht ha ne)
    (d.rest ht) (fun x y => (d.raw ha ht ne y x).symm)
    (fun x y => (r.farZZ hl ha ht ne.symm y x).symm) (r.controlledZ _ _ ne) (r.czsq ne)
  have ex (x : ℝ) : (q.ctrl (a :: l) t).x x =
      (lifted (q.ctrl l t) (parity (q.ctrl l t) (q.c a t)) (q.ctrl l a).z).x x := by
    simp only [ctrl]
    rw [r.rotation d hl ha ht ne, changeEcho]
    simp only [lifted, wrap, mul_assoc]
  exact congrArg₂ (Triple.mk (q.ctrl l a).z)
    (funext (r.diagonal d hl ha ht ne)) (funext ex)

theorem nextGood (d : Bank q l) (hl : l.Nodup) (ha : a ∉ l) (ht : t ∉ l) (ne : a ≠ t) :
    Faithful (q.ctrl (a :: l) t) := by
  rw [r.ordered d hl ha ht ne]
  exact liftedFaithful (pair (r.slice d hl ha ht ne))

theorem nextRest (d : Bank q l) (hl : l.Nodup) (ha : a ∉ l) (ht : t ∉ l) (ne : a ≠ t)
    (x y : ℝ) : Commute (q.z t x * (q.ctrl (a :: l) t).z (-x)) ((q.ctrl (a :: l) t).x y) := by
  have p := r.slice d hl ha ht ne
  have z := r.nextDiag d hl ha ht ne
  rw [r.ordered d hl ha ht ne] at z ⊢
  exact EchoProof.propagateRestricted p (pair p) (d.rest ht)
    (fun i j => (r.farZZ hl ha ht ne.symm j i).symm) z x y

-- Use only the one-control result to evaluate z₂. The third-wire
-- identities are proved before they enter the general induction.
theorem links : Links q := by
  intro a b t ab at' bt
  have h := r.full b a [] t (by simp [ab.symm]) (by simp [at'.symm, bt.symm])
  have g : Faithful (q.ctrl [a] t) := r.nextGood r.start (by simp) (by simp) (by simp) at'
  have k := r.nextBasis (l := []) (by simp) (by simp) (by simp) at'
  have neg := Faithful.zs g (show cis (-π) = cis π by simp [cis_neg])
  rw [r.diagonalCore g k (by simp) (by simp [ab.symm]) (by simp [at'.symm]) bt,
    mul_div_cancel_left₀ _ (by norm_num), neg, r.singleCZ ab, r.singleCZ at'] at h
  have right := congrArg (· * wrap (q.c b t) (q.cz a t)) h
  dsimp only at right
  rwa [mul_assoc, wsq (r.csq bt) (r.czsq at'), mul_one, one_mul, eq_comm] at right

end Gates.Rules
end Delorme
