import QCert.Delorme.Wires

/-!
# Disjoint wires

The recursive control construction introduces no gates outside its
target and control list. Only phase, H, Z and CX occur in that expansion.
-/

noncomputable section
namespace Delorme.Gates.Rules

variable {G I : Type} [Monoid G] {q : Gates I G} {a b t : I} {l : List I}

private structure Away (q : Gates I G) (d : G) (s : List I) : Prop where
  phase : ∀ x, Commute d (q.p x)
  had : ∀ i ∈ s, Commute d (q.h i)
  diag : ∀ i ∈ s, ∀ x, Commute d (q.z i x)
  cx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Commute d (q.c i j)

private theorem mulAway {c d : G} (h : Away q c l) (k : Away q d l) :
    Away q (c * d) l where
  phase x := (h.phase x).mul_left (k.phase x)
  had i hi := (h.had i hi).mul_left (k.had i hi)
  diag i hi x := (h.diag i hi x).mul_left (k.diag i hi x)
  cx i hi j hj ij := (h.cx i hi j hj ij).mul_left (k.cx i hi j hj ij)

private theorem outside {s : List I} {d : G} (h : Away q d s) (hl : l.Nodup)
    (ht : t ∉ l) (sub : t :: l ⊆ s) (x : ℝ) :
    Commute d ((q.ctrl l t).p x) ∧ Commute d ((q.ctrl l t).z x) ∧
    Commute d ((q.ctrl l t).x x) ∧ Commute d (q.rx l t x) := by
  induction l generalizing t x with
  | nil =>
    have mt := sub List.mem_cons_self
    have hh := h.had t mt
    have hz := h.diag t mt x
    exact ⟨h.phase x, hz, (hh.mul_right hz).mul_right hh,
      (h.phase _).mul_right ((hh.mul_right hz).mul_right hh)⟩
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.mp hl
    have tb : t ≠ b := fun e => ht (List.mem_cons.mpr (.inl e))
    have ht : t ∉ l := fun e => ht (List.mem_cons_of_mem _ e)
    have mt : t ∈ s := sub List.mem_cons_self
    have mb : b ∈ s := sub (List.mem_cons_of_mem _ List.mem_cons_self)
    have tail : b :: l ⊆ s := fun _ e => sub (List.mem_cons_of_mem _ e)
    have old : t :: l ⊆ s := by
      intro i e
      rcases List.mem_cons.mp e with rfl | e
      · exact mt
      · exact tail (List.mem_cons_of_mem _ e)
    have guard (y : ℝ) := (ih hl hb tail y).2.1
    have rotation (y : ℝ) : Commute d (q.rx l t y) := (ih hl ht old y).2.2.2
    have hh := h.had b mb
    have c := h.cx t mt b mb tb
    have mid := ((rotation (x/2)).mul_right hh).mul_right c
    have he : Commute d (q.rx (b :: l) t x) :=
      ((mid.mul_right (rotation (-(x/2)))).mul_right c).mul_right hh
    have th := h.had t mt
    exact ⟨guard x, (guard (x/2)).mul_right ((th.mul_right he).mul_right th),
      (guard (x/2)).mul_right he, he⟩

private theorem disjoint {i : I} (ha : a ∉ l) (hi : i ∈ l) : a ≠ i := by
  rintro rfl
  exact ha hi

private theorem absent (ha : a ∉ l) (ne : a ≠ t) : a ∉ t :: l := by simp [ne, ha]

variable (r : q.Rules)
include r

private theorem awayH (ha : a ∉ l) : Away q (q.h a) l where
  phase x := (r.ph x a).symm
  had i hi := r.hh a i (disjoint ha hi)
  diag i hi := r.hz a i (disjoint ha hi)
  cx i hi j hj ij := (r.ch i j a ij (disjoint ha hi).symm (disjoint ha hj).symm).symm

private theorem awayZ (ha : a ∉ l) (x : ℝ) : Away q (q.z a x) l where
  phase y := (r.pz y a x).symm
  had i hi := (r.hz i a (disjoint ha hi).symm x).symm
  diag i hi := r.zz a i (disjoint ha hi) x
  cx i hi j hj ij := (r.cz i j a ij (disjoint ha hi).symm (disjoint ha hj).symm x).symm

private theorem awayCX (ha : a ∉ l) (hb : b ∉ l) (ab : a ≠ b) : Away q (q.c a b) l where
  phase x := (r.pc x a b ab).symm
  had i hi := r.ch a b i ab (disjoint ha hi) (disjoint hb hi)
  diag i hi := r.cz a b i ab (disjoint ha hi) (disjoint hb hi)
  cx i hi j hj ij := r.cc a b i j ab ij (disjoint ha hi) (disjoint ha hj)
    (disjoint hb hi) (disjoint hb hj)

private theorem awayCZ (ha : a ∉ l) (hb : b ∉ l) (ab : a ≠ b) : Away q (q.cz a b) l :=
  mulAway (mulAway (r.awayH hb) (r.awayCX ha hb ab)) (r.awayH hb)

theorem farRx (hl : l.Nodup) (ht : t ∉ l) (ha : a ∉ l) (ne : a ≠ t) (x : ℝ) :
    Commute (q.h a) (q.rx l t x) :=
  (outside (r.awayH (a := a) (l := t :: l) (by simp [ne, ha])) hl ht (fun _ e => e) x).2.2.2

theorem farH (hl : l.Nodup) (ht : t ∉ l) (ha : a ∉ l) (ne : a ≠ t) (x : ℝ) :
    Commute (q.h a) ((q.ctrl l t).z x) :=
  (outside (r.awayH (absent ha ne)) hl ht (fun _ e => e) x).2.1

theorem farZ (hl : l.Nodup) (ht : t ∉ l) (ha : a ∉ l) (ne : a ≠ t) (x y : ℝ) :
    Commute (q.z a x) ((q.ctrl l t).x y) :=
  (outside (r.awayZ (absent ha ne) x) hl ht (fun _ e => e) y).2.2.1

theorem farZZ (hl : l.Nodup) (ht : t ∉ l) (ha : a ∉ l) (ne : a ≠ t) (x y : ℝ) :
    Commute (q.z a x) ((q.ctrl l t).z y) :=
  (outside (r.awayZ (absent ha ne) x) hl ht (fun _ e => e) y).2.1

theorem farCX (hl : l.Nodup) (ht : t ∉ l) (ha : a ∉ l) (hb : b ∉ l) (ab : a ≠ b)
    (at' : a ≠ t) (bt : b ≠ t) (x : ℝ) : Commute (q.c a b) ((q.ctrl l t).z x) :=
  (outside (r.awayCX (absent ha at') (absent hb bt) ab) hl ht (fun _ e => e) x).2.1

theorem farCZ (hl : l.Nodup) (ht : t ∉ l) (ha : a ∉ l) (hb : b ∉ l) (ab : a ≠ b)
    (at' : a ≠ t) (bt : b ≠ t) (x : ℝ) : Commute (q.cz a b) ((q.ctrl l t).x x) :=
  (outside (r.awayCZ (absent ha at') (absent hb bt) ab) hl ht (fun _ e => e) x).2.2.1

theorem farCZp (hl : l.Nodup) (ht : t ∉ l) (ha : a ∉ l) (hb : b ∉ l) (ab : a ≠ b)
    (at' : a ≠ t) (bt : b ≠ t) (x : ℝ) : Commute (q.cz a b) ((q.ctrl l t).p x) :=
  (outside (r.awayCZ (absent ha at') (absent hb bt) ab) hl ht (fun _ e => e) x).1

end Delorme.Gates.Rules
