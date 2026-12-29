import QCert.Delorme.Lift
import QCert.Delorme.Wires
import QCert.Delorme.Single

/-!
# Replacing the two-wire echo

The product of the original CZ and the lifted Z(π) commutes with the
old X. This compares their conjugations without assuming that either
involution commutes with the other.
-/

noncomputable section
namespace Delorme.EchoProof
open scoped Real

variable {G : Type} [Monoid G] {U V : Triple G} {g h z : ℝ → G} {C e : G}

private theorem cancel (f : Faithful U) (a : ℝ) : U.z (-a) * U.z a = 1 := by
  refine f (.mul (.z (-a)) (.z a)) ?_
  rw [zGate_add, neg_add_cancel, zGate_zero]
  exact .unit

private theorem square (f : Faithful U) : U.z π * U.z π = 1 := by
  refine f (.mul (.z π) (.z π)) ?_
  have turn : zGate (2 * π) = zGate 0 := by simp [zGate]
  rw [zGate_add, ← two_mul, turn, zGate_zero]
  exact .unit

private theorem insert {x y d k r s : G} (p : x = d * k) (q : y = r * s)
    (comm : Commute k r) : x * y = d * r * (k * s) := by
  rw [p, q, mul_assoc d k, ← mul_assoc k r, comm.eq, mul_assoc r, mul_assoc d r]

private theorem compare {k x : G} (ee : e * e = 1) (kk : k * k = 1)
    (comm : Commute (e * k) x) : wrap e x = wrap k x := by
  calc
    wrap e x = e * (x * (e * k)) * k := by
      rw [wrap, mul_assoc e x e, mul_assoc e _ k, mul_assoc x, mul_assoc e k k, kk, mul_one]
    _ = e * ((e * k) * x) * k := by rw [comm.eq]
    _ = wrap k x := by rw [← mul_assoc e (e * k), ← mul_assoc e e, ee, one_mul, wrap]

/-- Each phase in the two-wire CZ is a correction followed by the
corresponding controlled phase. Move all three corrections to the left. -/
theorem echo (r : PairRules U V g) (j : Joint U V g) (cc : C * C = 1)
    (vz : ∀ a, V.z a = wrap C (U.z a))
    (cx : ∀ b, Commute C (U.x b)) (cg : ∀ a, Commute C (g a))
    (hx : ∀ a b, Commute (h a) (U.x b))
    (restrict : ∀ a b, Commute (z a * U.z (-a)) (U.x b))
    (zv : ∀ a b, Commute (z a) (V.z b))
    (gz : ∀ a b, Commute (g a) (z b))
    (phase : e = h (π / 2) * z (π / 2) * wrap C (z (-(π / 2))))
    (ee : e * e = 1) (b : ℝ) :
    wrap e (U.x b) = wrap ((lifted U V g).z π) (U.x b) := by
  let t := π / 2
  let Δ := fun a => z a * U.z (-a)
  have expand (a) : z a = Δ a * U.z a := by
    dsimp only [Δ]
    rw [mul_assoc, cancel r.plain, mul_one]
  have head : h t = h t * g (-t) * g t := by
    rw [mul_assoc, r.gAdd, neg_add_cancel, r.gZero, mul_one]
  have parity : wrap C (z (-t)) = wrap C (Δ (-t)) * V.z (-t) := by
    rw [vz, ← wmul cc, ← expand]
  have guard (a) : Commute (g t) (Δ a) :=
    (gz t a).mul_right (r.gu (.z (-a)) t)
  have move : Commute (U.z t) (wrap C (Δ (-t))) := by
    have d : Commute (V.z t) (Δ (-t)) :=
      (zv (-t) t).symm.mul_right (r.zz t (-(-t)))
    rw [vz] at d
    simpa only [twice cc] using wcomm cc d
  have diff : e = h t * g (-t) * (Δ t * wrap C (Δ (-t))) * (lifted U V g).z π := by
    rw [phase, mul_assoc]
    have p := insert head (insert (expand t) parity move)
      ((guard t).mul_right (wpush cc (cg t) (guard (-t))))
    rw [← mul_assoc (g t)] at p
    exact p
  have kk := square (liftedFaithful j)
  apply compare ee kk
  rw [diff, mul_assoc, kk, mul_one]
  exact ((hx t b).mul_left (r.gu (.x b) (-t))).mul_left
    ((restrict t b).mul_left (wpush cc (cx b) (restrict (-t) b).symm).symm)

/-- Propagate the residual phase law to the enlarged control list. -/
theorem propagateRestricted (r : PairRules U V g) (j : Joint U V g)
    (restrict : ∀ a b, Commute (z a * U.z (-a)) (U.x b))
    (gz : ∀ a b, Commute (g a) (z b))
    (zl : ∀ a b, Commute (z a) ((lifted U V g).z b)) (a b : ℝ) :
    Commute (z a * (lifted U V g).z (-a)) ((lifted U V g).x b) := by
  have same (s t) : Commute (U.z s) (U.z t) := by
    refine r.plain (.mul (.z s) (.z t)) ?_
    rw [zGate_add, add_comm, ← zGate_add]
    exact .mul (.z t) (.z s)
  have uz : Commute (U.z (-a)) ((lifted U V g).z π) :=
    ((r.gu (.z (-a)) (π / 2)).symm.mul_right (same (-a) (π / 2))).mul_right
      (r.zz (-(π / 2)) (-a)).symm
  have dz := (zl a π).mul_left uz
  have dg := (gz (b / 2) a).symm.mul_left (r.gu (.z (-a)) (b / 2)).symm
  have dx : Commute (z a * U.z (-a)) ((lifted U V g).x b) :=
    (((dg.mul_right (restrict a (b / 2))).mul_right dz).mul_right
      (restrict a (-(b / 2)))).mul_right dz
  have p := dx.mul_left (liftedRestricted j a b)
  rw [← mul_assoc, mul_assoc (z a) (U.z (-a)), cancel r.plain, mul_one] at p
  exact p

end Delorme.EchoProof
