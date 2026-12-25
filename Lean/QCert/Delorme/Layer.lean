import QCert.Delorme.Wires
import QCert.Delorme.Single
import QCert.Delorme.Lift

/-! Local two-wire consequences of Figure 2 and the induction invariant. -/
noncomputable section
namespace Delorme
open scoped Real
variable {G I : Type} [Monoid G] {q : Gates I G} {a b t : I} {l : List I}

namespace Faithful
variable {A : Triple G} (f : Faithful A)
include f

theorem same {u v m n} (h : Word A u m) (k : Word A v n) (e : m = n) : u = v :=
  f h (e.symm ▸ k)

theorem z0 : A.z 0 = 1 := f.same (.z 0) .unit zGate_zero
theorem za (x y : ℝ) : A.z x * A.z y = A.z (x+y) :=
  f.same (.mul (.z x) (.z y)) (.z _) (zGate_add x y)
theorem zs {x y : ℝ} (e : cis x = cis y) : A.z x = A.z y :=
  f.same (.z x) (.z y) (by simp only [zGate, e])
theorem zn (x : ℝ) : A.z x * A.z (-x) = 1 := by rw [f.za, add_neg_cancel, f.z0]
theorem zi : A.z π * A.z π = 1 := by
  rw [f.za, f.zs (show cis (π + π) = cis 0 by rw [← two_mul, cis_two_pi, cis_zero]), f.z0]
theorem zz (x y : ℝ) : Commute (A.z x) (A.z y) :=
  show _ * _ = _ * _ by rw [f.za, add_comm, f.za]
theorem pc (x : ℝ) {u m} (w : Word A u m) : Commute (A.p x) u :=
  f.same (.mul (.p x) w) (.mul w (.p x)) (pGate_comm x m).eq
theorem pn (x : ℝ) : A.p (-x) * A.p x = 1 :=
  f.same (.mul (.p _) (.p _)) .unit (by rw [pGate_add, neg_add_cancel, pGate_zero])
end Faithful

def parity (A : Triple G) (c : G) : Triple G :=
  ⟨fun x => wrap c (A.p x), fun x => wrap c (A.z x), fun x => wrap c (A.x x)⟩

theorem unParity {A : Triple G} {c : G} (hc : c * c = 1) {v m} (w : Word (parity A c) v m) :
    Word A (wrap c v) m := by
  induction w with
  | unit => rw [wone hc]; exact .unit
  | mul _ _ i j => rw [wmul hc]; exact i.mul j
  | p a => simp only [parity, twice hc]; exact .p a
  | z a => simp only [parity, twice hc]; exact .z a
  | x a => simp only [parity, twice hc]; exact .x a

theorem parityFaithful {A : Triple G} {c : G} (hc : c * c = 1) (f : Faithful A) :
    Faithful (parity A c) := by
  intro u v m w y
  simpa only [twice hc] using congrArg (wrap c) (f (unParity hc w) (unParity hc y))

namespace Gates.Rules
variable (r : q.Rules)
include r

theorem baseOK (t : I) : Faithful (q.ctrl [] t) :=
  single (q.base t) ⟨r.pTurn, r.pAdd, fun x y => r.pz x t y,
    fun x y => ((r.ph x t).mul_right (r.pz x t y)).mul_right (r.ph x t),
    r.zTurn t, ⟨_, r.hhId t, fun _ => rfl⟩, r.convert t⟩

theorem z0 (t : I) : q.z t 0 = 1 := Faithful.z0 (r.baseOK t)
theorem csq (at' : a ≠ t) : q.c a t * q.c a t = 1 := by
  simpa only [r.z0, wrap, mul_one] using r.cxPhase a t at' 0

theorem czsq (at' : a ≠ t) : q.cz a t * q.cz a t = 1 :=
  wsq (r.hhId t) (r.csq at')

theorem flip (at' : a ≠ t) (x : ℝ) :
    wrap (q.c a t) (q.z t x) = wrap (q.c t a) (q.z a x) := by
  have sw : wrap (q.c a t) (q.c t a) = q.swap a t := by
    rw [wrap, r.bg a t at', mul_assoc, r.csq at', mul_one]
  have h := r.cxPhase t a at'.symm x
  have k := congrArg (wrap (q.c a t)) h
  rw [wwrap (r.csq at'), sw, wwrap (r.sw a t at'), r.reverse a t at', r.slide a t at'] at k
  exact k.symm

theorem orient (at' : a ≠ t) : q.cz t a = q.cz a t := by
  rw [r.controlledZ t a at'.symm, r.controlledZ a t at', r.flip at', (r.zz _ _ at' _ _).eq]

theorem axis0 (at' : a ≠ t) (x : ℝ) : Commute (q.c a t) ((q.base t).x x) := by
  have p := wpush (r.hhId a) (r.hz a t at' x) (ofFix (r.csq at'.symm)
    (r.cxPhase _ _ at'.symm x)).symm
  change Commute _ (q.cz t a) at p
  rw [r.orient at'] at p
  have h := wcomm (r.hhId t) p.symm
  unfold cz at h
  rw [twice (r.hhId t)] at h
  exact h

theorem parity0 (at' : a ≠ t) (x y : ℝ) :
    Commute (wrap (q.c a t) (q.z t x)) (q.z t y) := by
  rw [r.flip at' x]
  exact (wpush (r.csq at'.symm) (ofFix (r.csq at'.symm) (r.cxPhase _ _ at'.symm y))
    (r.zz t a at'.symm y x)).symm

/-- Induction invariant for an arbitrary bank of shared controls. -/
structure Bank (q : Gates I G) (l : List I) : Prop where
  good : ∀ {t}, t ∉ l → Faithful (q.ctrl l t)
  basis : ∀ {t}, t ∉ l → ∀ x, wrap (q.h t) ((q.ctrl l t).x x) = (q.ctrl l t).z x
  rest : ∀ {t}, t ∉ l → ∀ x y, Commute (q.z t x * (q.ctrl l t).z (-x)) ((q.ctrl l t).x y)
  diag : ∀ {t}, t ∉ l → ∀ x y, Commute (q.z t x) ((q.ctrl l t).z y)
  guards : ∀ {a t}, a ∉ l → t ∉ l → a ≠ t → ∀ x, Commute (q.c a t) ((q.ctrl l a).z x)
  axis : ∀ {a t}, a ∉ l → t ∉ l → a ≠ t → ∀ x, Commute (q.c a t) ((q.ctrl l t).x x)
  plain : ∀ {a t}, a ∉ l → t ∉ l → a ≠ t → ∀ x y, Commute ((q.ctrl l a).z x) ((q.ctrl l t).z y)
  par : ∀ {a t}, a ∉ l → t ∉ l → a ≠ t → ∀ x y,
    Commute (wrap (q.c a t) ((q.ctrl l t).z x)) ((q.ctrl l t).z y)
  raw : ∀ {a t}, a ∉ l → t ∉ l → a ≠ t → ∀ x y,
    Commute (wrap (q.c a t) ((q.ctrl l t).z x)) (q.z t y)
  old : ∀ {a t}, a ∉ l → t ∉ l → a ≠ t → ∀ x, Commute (q.c a t) ((q.ctrl l t).p x)

theorem start : Bank q [] where
  good := fun {t} _ => r.baseOK t
  basis := fun {t} _ x => twice (r.hhId t) (q.z t x)
  rest := by
    intro t _ x y
    rw [show q.z t x * (q.ctrl [] t).z (-x) = 1 from Faithful.zn (r.baseOK t) x]
    exact Commute.one_left _
  diag := fun {t} _ x y => Faithful.zz (r.baseOK t) x y
  guards := fun _ _ h x => ofFix (r.csq h) (r.cxPhase _ _ h x)
  axis := fun _ _ h => r.axis0 h
  plain := fun _ _ h => r.zz _ _ h
  par := fun _ _ h => r.parity0 h
  raw := fun _ _ h => r.parity0 h
  old := fun _ _ h x => (r.pc x _ _ h).symm

end Gates.Rules
end Delorme
