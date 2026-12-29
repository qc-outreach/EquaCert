import QCert.Minimality.Engine

/-! Applying a rule on its own wires. Shared with the qutrit Clifford refinement. -/
namespace QCert.Minimality.OnWidth

theorem Gen.pad_zero_heq {G : ℕ → Type} {k : ℕ} (g : Gen G k) : HEq (g.pad 0) g := by
  induction g with
  | @gate0 n c => exact heq_index (Nat.zero_add n) (fun t => (Gen.gate0 c : Gen G t))
  | @gate1 n c => exact heq_index (Nat.zero_add n) (fun t => (Gen.gate1 c : Gen G (t + 1)))
  | @gate2 n c => exact heq_index (Nat.zero_add n) (fun t => (Gen.gate2 c : Gen G (t + 2)))
  | @gate3 n c => exact heq_index (Nat.zero_add n) (fun t => (Gen.gate3 c : Gen G (t + 3)))
  | @up n g ih => exact heq_up (Nat.zero_add n) ih

theorem pad_zero_heq {G : ℕ → Type} {k : ℕ} (w : Circuit G k) : HEq (Circuit.pad 0 w) w := by
  induction w using FreeMonoid.inductionOn' with
  | one => rw [map_one]; exact heq_index (Nat.zero_add k) (fun t => (1 : Circuit G t))
  | mul_of g w ih =>
    rw [map_mul]
    exact heq_mul (Nat.zero_add k) (heq_of (Nat.zero_add k) (Gen.pad_zero_heq g)) ih

/-- A rule on its own wires is a derivable equation there. -/
theorem rule_derivable {G : ℕ → Type} {R : CRel G} {k : ℕ} {w v : Circuit G k} (r : R k w v) :
    Derivable (Lift (Padded R) k) w v :=
  Derivable.of (lift_cast (Nat.zero_add k) (pad_zero_heq w) (pad_zero_heq v)
    (Lift.rule (Padded.pad 0 r)))

end QCert.Minimality.OnWidth
