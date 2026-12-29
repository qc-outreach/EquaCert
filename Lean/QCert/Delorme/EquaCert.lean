import QCert.Delorme.LocalGates
import QCert.Circuit.Agreement

/-! Delorme 3.33 using the native EquaCert circuit, evaluator and PROP. -/
noncomputable section
namespace Delorme.Placement
variable {n : ℕ}

theorem agrees : QCert.Routing.Agrees (d := 2) actions ops where
  scalar := by
    intro m g f s
    cases g
    rfl
  single := by
    intro m e g f s
    refine Eq.trans ?_ (local_one g (f ∘ e.put) s)
    cases g <;> simp only [actions, gatesOp, action, act, e.read, e.write, Function.comp_apply]
  pair := by
    intro m e g f s
    refine Eq.trans ?_ (local_two g (f ∘ e.put) s)
    have ne := e.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    cases g <;> simp [actions, gatesOp, ne, e.read, e.write]
  triple := by intro m e g; exact nomatch g

/-- Input-first and operator-order indexing differ by transpose, without
complex conjugation. This holds for every native circuit over this alphabet. -/
theorem native_matrix (w : QCert.Circuit Gate n) :
    (ops.eval n w).transpose = matrix w :=
  Matrix.ext fun i j => (agrees.entry w i j).symm

theorem eval_route_eq (w : Circuit (Fin n)) :
    (ops.eval n (route w)).transpose = denote w :=
  (native_matrix _).trans (matrix_route w)

/-- Completeness for the routed language, including arbitrary spectator wires. -/
theorem complete_native {l : List (Fin n)} {t : Fin n} (hl : l.Nodup) (ht : t ∉ l)
    (u v : TargetWord)
    (h : ops.eval n (route (u.compile l t)) = ops.eval n (route (v.compile l t))) :
    theory.Proves n (route (u.compile l t)) (route (v.compile l t)) := by
  apply complete hl ht
  rw [← native_matrix, ← native_matrix, h]

def circuit (n : ℕ) (u : TargetWord) : QCert.Circuit Gate (n+1) :=
  route (ordered n u)

/-- Theorem 3.33 in EquaCert's operator convention, on exactly n+1 wires.
The conclusion uses the original placed rule instances in a PROP. -/
theorem theorem3_33_native (n : ℕ) (u v : TargetWord)
    (h : ops.eval (n+1) (circuit n u) = ops.eval (n+1) (circuit n v)) :
    theory.Proves (n+1) (circuit n u) (circuit n v) := by
  apply route_derivation
  apply theorem3_33_exact
  rw [← eval_route_eq, ← eval_route_eq]
  exact congrArg Matrix.transpose h

/-- The same result in the common restricted-completeness API. -/
theorem completeOn (n : ℕ) :
    QCert.CompleteOn (QCert.Lift (QCert.Padded (theory.Base (fun _ => True))) (n+1))
      (circuit n) (fun u => ops.eval (n+1) (circuit n u)) :=
  theorem3_33_native n

end Delorme.Placement
