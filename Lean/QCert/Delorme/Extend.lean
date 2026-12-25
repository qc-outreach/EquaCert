import QCert.Delorme.Advance
import QCert.Delorme.Triangle

/-! Propagate the commutations between different targets when a new
control is added to the shared list. -/
noncomputable section
namespace Delorme.Gates.Rules

variable {G I : Type} [Monoid G] {q : Gates I G} {a b t : I} {l : List I}

private theorem splitCons (ha : a ∉ b :: l) : a ≠ b ∧ a ∉ l :=
  not_or.mp (mt List.mem_cons.mpr ha)

private theorem removeFactor {u v x : G} (uu : u * u = 1)
    (uv : Commute u v) (ux : Commute u x) :
    wrap (u * v) x = wrap v x := by
  calc
    wrap (u * v) x = (v * u) * x * (u * v) := by rw [← uv.eq]; rfl
    _ = wrap v (wrap u x) := by simp only [wrap, mul_assoc]
    _ = wrap v x := by rw [wfix uu ux]

variable (r : q.Rules)
include r

theorem nextGuards (L : Links q) (d : Bank q l) (hl : l.Nodup) (hb : b ∉ l)
    (ha : a ∉ b :: l) (ht : t ∉ b :: l) (ne : a ≠ t) (x : ℝ) :
    Commute (q.c a t) ((q.ctrl (b :: l) a).z x) := by
  obtain ⟨ab, ha⟩ := splitCons ha
  obtain ⟨tb, ht⟩ := splitCons ht
  rw [r.diagonal d hl hb ha ab.symm]
  refine ((r.farCX hl hb ha ht ne ab tb _).mul_right (d.guards ha ht ne _)).mul_right ?_
  have h : Commute (wrap (q.c b a) (q.c a t)) ((q.ctrl l a).z (-(x/2))) := by
    rw [r.triangle L ab.symm tb.symm ne]
    exact (r.farCX hl ha hb ht tb.symm ab.symm ne.symm _).mul_left (d.guards ha ht ne _)
  simpa only [twice (r.csq ab.symm)] using wcomm (r.csq ab.symm) h

theorem nextAxis (L : Links q) (d : Bank q l) (hl : l.Nodup) (hb : b ∉ l)
    (ha : a ∉ b :: l) (ht : t ∉ b :: l) (ne : a ≠ t) (x : ℝ) :
    Commute (q.c a t) ((q.ctrl (b :: l) t).x x) := by
  obtain ⟨ab, ha⟩ := splitCons ha
  obtain ⟨tb, ht⟩ := splitCons ht
  simp only [ctrl, r.rotation d hl hb ht tb.symm]
  refine (r.farCX hl hb ha ht ne ab tb _).mul_right ((d.axis ha ht ne _).mul_right ?_)
  have hz : Commute (q.cz b a) (q.cz b t) := by
    rw [r.orient ab, r.orient tb]
    exact wcomm (r.hhId b) (r.commonTarget L ne ab tb)
  apply ofFix (r.csq ne)
  rw [wwrap (r.csq ne), L ab.symm tb.symm ne, wfix (r.csq ne) (d.axis ha ht ne _)]
  exact removeFactor (r.czsq ab.symm) hz (r.farCZ hl ht hb ha ab.symm tb.symm ne _)

/-- It suffices to pass the two old diagonals and the parity CX. -/
private theorem passesDiagonal (d : Bank q l) (hl : l.Nodup)
    (hb : b ∉ l) (ht : t ∉ l) (bt : b ≠ t) {u : G}
    (guard : ∀ i, Commute u ((q.ctrl l b).z i))
    (target : ∀ i, Commute u ((q.ctrl l t).z i))
    (cx : Commute u (q.c b t)) (y : ℝ) :
    Commute u ((q.ctrl (b :: l) t).z y) := by
  rw [r.diagonal d hl hb ht bt]
  exact ((guard _).mul_right (target _)).mul_right (wpush (r.csq bt) cx.symm (target _))

theorem nextPlain (L : Links q) (d : Bank q l) (hl : l.Nodup) (hb : b ∉ l)
    (ha : a ∉ b :: l) (ht : t ∉ b :: l) (ne : a ≠ t) (x y : ℝ) :
    Commute ((q.ctrl (b :: l) a).z x) ((q.ctrl (b :: l) t).z y) := by
  obtain ⟨ab, ha⟩ := splitCons ha
  obtain ⟨tb, ht⟩ := splitCons ht
  have guard := r.passesDiagonal d hl hb ht tb.symm (Faithful.zz (d.good hb) (x/2))
    (d.plain hb ht tb.symm (x/2)) (d.guards hb ht tb.symm (x/2)).symm y
  have target (s) := r.passesDiagonal d hl hb ht tb.symm (d.plain ha hb ab s)
    (d.plain ha ht ne s) (r.farCX hl ha hb ht tb.symm ab.symm ne.symm s).symm y
  have cx := r.passesDiagonal d hl hb ht tb.symm (d.guards hb ha ab.symm)
    (r.farCX hl ht hb ha ab.symm tb.symm ne) (r.commonSource L ab.symm tb.symm ne) y
  rw [r.diagonal d hl hb ha ab.symm]
  exact (guard.mul_left (target _)).mul_left (wpush (r.csq ab.symm) cx (target _).symm).symm

-- Keep the same arguments as the other steps. Here disjointness alone suffices.
set_option linter.unusedVariables false in
theorem nextOld (L : Links q) (d : Bank q l) (hl : l.Nodup) (hb : b ∉ l)
    (ha : a ∉ b :: l) (ht : t ∉ b :: l) (ne : a ≠ t) (x : ℝ) :
    Commute (q.c a t) ((q.ctrl (b :: l) t).p x) := by
  obtain ⟨ab, ha⟩ := splitCons ha
  obtain ⟨tb, ht⟩ := splitCons ht
  exact r.farCX hl hb ha ht ne ab tb x

end Delorme.Gates.Rules
