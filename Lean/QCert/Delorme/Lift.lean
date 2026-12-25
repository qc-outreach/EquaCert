import QCert.Delorme.One

/-!
# Adjoining a control

Expand the new Z and X using the previous target, its parity conjugate
and a phase on the guard. The two sectors of each resulting word are
the identity and its original one-qubit matrix, including the scalar.
-/

noncomputable section
namespace Delorme
open scoped Real

variable {G : Type} [Monoid G]

/-- Opposite half phases on the plain and parity targets. -/
def tz (U V : Triple G) (g : ℝ → G) (a : ℝ) : G :=
  g (a / 2) * U.z (a / 2) * V.z (-(a / 2))

def lifted (U V : Triple G) (g : ℝ → G) : Triple G where
  p := g
  z := tz U V g
  x := fun a => g (a / 2) * U.x (a / 2) * tz U V g π * U.x (-(a / 2)) * tz U V g π

private theorem zAdd (a b : ℝ) : zGate a * zGate b = zGate (a + b) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [zGate, Matrix.mul_apply, Fin.sum_univ_two, cis_add]

private theorem xAdd (a b : ℝ) : xGate a * xGate b = xGate (a + b) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [xGate, Matrix.mul_apply, Fin.sum_univ_two, cis_add] <;> ring

private theorem zCancel (a : ℝ) : zGate a * zGate (-a) = 1 := by
  rw [zAdd, add_neg_cancel]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [zGate, Matrix.one_apply]

private theorem xCancel (a : ℝ) : xGate a * xGate (-a) = 1 := by
  rw [xAdd, add_neg_cancel]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [xGate, Matrix.one_apply]

private theorem oppositeZ (a : ℝ) :
    xGate π * zGate (-a) * xGate π = cis (-a) • zGate a := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [xGate, zGate, Matrix.mul_apply, Fin.sum_univ_two, ← cis_add]

private theorem oppositeX (a : ℝ) :
    zGate π * xGate (-a) * zGate π = cis (-a) • xGate a := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [xGate, zGate, Matrix.mul_apply, Fin.sum_univ_two, ← mul_div_assoc,
      mul_add, mul_sub, ← cis_add] <;> ring

private theorem factor (f : ℝ → Mat₂) (add : ∀ a b, f a * f b = f (a + b)) (a : ℝ) :
    pGate (a / 2) * f (a / 2) * (cis (-(a / 2)) • f (a / 2)) = f a := by
  rw [pGate, smul_mul_assoc, one_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← cis_add, add_neg_cancel, cis_zero, one_smul, add, add_halves]

private theorem zSectors {U V : Triple G} {g : ℝ → G} (a : ℝ) :
    Sectors U V g (tz U V g a) 1 (zGate a) := by
  have w : Sectors U V g (tz U V g a) _ _ :=
    ((Sectors.guard (a / 2)).mul (.plain (.z (a / 2)))).mul (.parity (.z (-(a / 2))))
  rw [one_mul, zCancel, oppositeZ, factor zGate zAdd] at w
  exact w

private theorem xSectors {U V : Triple G} {g : ℝ → G} (a : ℝ) :
    Sectors U V g ((lifted U V g).x a) 1 (xGate a) := by
  have w : Sectors U V g ((lifted U V g).x a) _ _ :=
    ((((Sectors.guard (a / 2)).mul (.plain (.x (a / 2)))).mul (zSectors π)).mul
      (.plain (.x (-(a / 2))))).mul (zSectors π)
  rw [one_mul, mul_one, mul_one, xCancel,
      mul_assoc (pGate _ * xGate _ * zGate _), mul_assoc (pGate _ * xGate _),
      ← mul_assoc (zGate _), oppositeX, factor xGate xAdd] at w
  exact w

theorem liftedWord {U V : Triple G} {g : ℝ → G} {u m}
    (w : Word (lifted U V g) u m) : Sectors U V g u 1 m := by
  induction w with
  | unit => exact .unit
  | p a => exact .guard a
  | z a => exact zSectors a
  | x a => exact xSectors a
  | mul _ _ ih ik => simpa only [one_mul] using ih.mul ik

theorem liftedFaithful {U V : Triple G} {g : ℝ → G} (j : Joint U V g) :
    Faithful (lifted U V g) :=
  fun {_ _ _} u v => j (liftedWord u) (liftedWord v)

/-- The residual Z is trivial on the enabled sector, and the lifted X
is trivial on the disabled sector. -/
theorem liftedRestricted {U V : Triple G} {g : ℝ → G} (j : Joint U V g) (a b : ℝ) :
    Commute (U.z a * (lifted U V g).z (-a)) ((lifted U V g).x b) := by
  have z : Sectors U V g (U.z a * (lifted U V g).z (-a)) (zGate a) 1 := by
    simpa only [mul_one, zCancel] using
      (Sectors.plain (U := U) (.z a)).mul (zSectors (V := V) (g := g) (-a))
  have x := xSectors (U := U) (V := V) (g := g) b
  exact j (z.mul x) (by simpa only [one_mul, mul_one] using x.mul z)

end Delorme
