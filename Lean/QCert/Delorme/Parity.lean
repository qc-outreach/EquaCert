import QCert.Delorme.Advance
import QCert.Delorme.Triangle

/-!
# Parity and diagonal commutation at the next width

A pair of CXs with common target can be replaced using the triangle.
The extra conjugation then acts on the controls only. This lets us use
the previous bank even for the doubly conjugated factor.
-/

noncomputable section
namespace Delorme.Gates.Rules

variable {G I : Type} [Monoid G] {q : Gates I G} {a b t : I} {l : List I}
variable (r : q.Rules)
include r

private theorem doubleParity (L : Links q) (ab : a ≠ b) (ne : a ≠ t) (bt : b ≠ t)
    {u : G} (h : Commute (q.c a b) u) :
    wrap (q.c a t) (wrap (q.c b t) u) = wrap (q.c a b) (wrap (q.c b t) u) := by
  rw [wwrap (r.csq ab), wfix (r.csq ab) h, r.triangle L ab ne bt]
  simp only [wrap, mul_assoc]
  rw [(r.commonTarget L ab ne bt).eq]

private theorem doubleComm (L : Links q) (ab : a ≠ b) (ne : a ≠ t) (bt : b ≠ t)
    {u v : G} (hu : Commute (q.c a b) u) (hv : Commute (q.c a b) v)
    (h : Commute (wrap (q.c b t) u) v) :
    Commute (wrap (q.c a t) (wrap (q.c b t) u)) v := by
  rw [r.doubleParity L ab ne bt hu]
  exact (wpush (r.csq ab) hv h.symm).symm

theorem nextRaw (L : Links q) (d : Bank q l) (hl : l.Nodup) (hb : b ∉ l)
    (ha : a ∉ b :: l) (ht : t ∉ b :: l) (ne : a ≠ t) (x y : ℝ) :
    Commute (wrap (q.c a t) ((q.ctrl (b :: l) t).z x)) (q.z t y) := by
  obtain ⟨ab, ha⟩ := (not_or.mp ∘ mt List.mem_cons.mpr) ha
  obtain ⟨tb, ht⟩ := (not_or.mp ∘ mt List.mem_cons.mpr) ht
  have bt := Ne.symm tb
  rw [r.diagonal d hl hb ht bt, wmul (r.csq ne), wmul (r.csq ne),
    wfix (r.csq ne) (r.farCX hl hb ha ht ne ab tb _)]
  exact ((r.farZZ hl hb ht tb y _).symm.mul_left (d.raw ha ht ne _ y)).mul_left
    (r.doubleComm L ab ne bt (r.farCX hl ht ha hb ab ne bt _)
      (r.cz _ _ _ ab ne bt y) (d.raw hb ht bt _ y))

theorem nextPar (L : Links q) (d : Bank q l) (hl : l.Nodup) (hb : b ∉ l)
    (ha : a ∉ b :: l) (ht : t ∉ b :: l) (ne : a ≠ t) (x y : ℝ) :
    Commute (wrap (q.c a t) ((q.ctrl (b :: l) t).z x)) ((q.ctrl (b :: l) t).z y) := by
  obtain ⟨ab, ha⟩ := (not_or.mp ∘ mt List.mem_cons.mpr) ha
  obtain ⟨tb, ht⟩ := (not_or.mp ∘ mt List.mem_cons.mpr) ht
  have bt := Ne.symm tb
  let g := (q.ctrl l b).z
  let u := (q.ctrl l t).z
  let v (i : ℝ) := wrap (q.c b t) (u i)
  have fg (i : ℝ) : Commute (q.c a t) (g i) := r.farCX hl hb ha ht ne ab tb i
  have gu (i j : ℝ) : Commute (g i) (u j) := d.plain hb ht bt i j
  have gv (i j : ℝ) : Commute (g i) (v j) :=
    wpush (r.csq bt) (d.guards hb ht bt i) (gu i j)
  have fu (i j : ℝ) : Commute (wrap (q.c a t) (u i)) (u j) := d.par ha ht ne i j
  have fv (i j : ℝ) : Commute (wrap (q.c a t) (v i)) (u j) :=
    r.doubleComm L ab ne bt (r.farCX hl ht ha hb ab ne bt i)
      (r.farCX hl ht ha hb ab ne bt j) (d.par hb ht bt i j)
  -- Conjugating both sides by CX(b,t) exchanges the two right factors.
  have fuv (i j : ℝ) : Commute (wrap (q.c a t) (u i)) (v j) := by
    have h := wcomm (r.csq bt) (fv i j)
    unfold v at h
    rw [wswap (r.commonTarget L ab ne bt).symm, twice (r.csq bt)] at h
    exact h
  have fvv (i j : ℝ) : Commute (wrap (q.c a t) (v i)) (v j) := by
    rw [show v i = wrap (q.c b t) (u i) from rfl, wswap (r.commonTarget L ab ne bt)]
    exact wcomm (r.csq bt) (fu i j)
  rw [r.diagonal d hl hb ht bt, r.diagonal d hl hb ht bt, wmul (r.csq ne),
    wmul (r.csq ne), wfix (r.csq ne) (fg _)]
  -- Commute each of the three left factors through the same product.
  refine Commute.mul_left (Commute.mul_left ?_ ?_) ?_
  · exact ((Faithful.zz (d.good hb) _ _).mul_right (gu _ _)).mul_right (gv _ _)
  · exact ((wpush (r.csq ne) (fg _) (gu _ _)).symm.mul_right (fu _ _)).mul_right (fuv _ _)
  · exact ((wpush (r.csq ne) (fg _) (gv _ _)).symm.mul_right (fv _ _)).mul_right (fvv _ _)

end Delorme.Gates.Rules
