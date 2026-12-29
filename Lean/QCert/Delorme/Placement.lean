import QCert.Circuit.Routing
import QCert.Circuit.Placed
import QCert.Delorme.Sectors
import QCert.Delorme.SwapAction

/-! A same-width realisation of the named-wire presentation in EquaCert.
The PROP has one axiom per placed instance of the source equations, including
the wire laws. This translation makes no minimality claim. -/
noncomputable section
namespace Delorme.Placement
variable {n : ℕ}

inductive Gate : ℕ → Type
  | p (a : ℝ) : Gate 0
  | h : Gate 1
  | z (a : ℝ) : Gate 1
  | cx : Gate 2
  | swap : Gate 2

abbrev Letter (n : ℕ) := Primitive (Fin n)

def emit : Letter n → QCert.Circuit Gate n
  | .p a => QCert.Circuit.g0 (.p a)
  | .h i => FreeMonoid.of (QCert.Routing.unary Gate.h i.val i.isLt)
  | .z i a => FreeMonoid.of (QCert.Routing.unary (Gate.z a) i.val i.isLt)
  | .c i j h => QCert.Routing.binary Gate.swap Gate.cx i j h
  | .swap i j h => QCert.Routing.binary Gate.swap Gate.swap i j h

def route (u : Circuit (Fin n)) : QCert.Circuit Gate n :=
  QCert.Placed.translate (X := Letter) emit u

def actions (n : ℕ) : QCert.Routing.Actions Gate (Fin n) (Op (Fin n)) where
  scalar
    | .p a => (gatesOp _).p a
  single
    | .h => (gatesOp _).h
    | .z a => fun i => (gatesOp _).z i a
  pair
    | .cx => (gatesOp _).c
    | .swap => (gatesOp _).swap
  triple g := nomatch g

theorem swap_law : (actions n).Covariant Gate.swap := by
  intro i j h g a b
  cases g with
  | cx => exact swap_wrap_c h a b
  | swap => exact swap_wrap_swap h a b

theorem eval_emit (x : Letter n) :
    (actions n).eval id (emit x) = runCircuit (FreeMonoid.of x) := by
  cases x with
  | p a => rfl
  | h i | z i a =>
    rw [emit, QCert.Routing.Actions.eval_of, QCert.Routing.Actions.read_unary]
    rfl
  | c i j h | swap i j h =>
    rw [emit, QCert.Routing.Actions.eval_binary swap_law]
    rfl

theorem eval_route (w : Circuit (Fin n)) :
    (actions n).eval id (route w) = runCircuit w := by
  unfold route
  induction w using FreeMonoid.inductionOn' with
  | one => rw [QCert.Placed.translate_one, QCert.Routing.Actions.eval_one, map_one]
  | mul_of g _ ih =>
    rw [QCert.Placed.translate_mul, QCert.Placed.translate_of, QCert.Routing.Actions.eval_mul,
      eval_emit, ih, map_mul]

def matrix (w : QCert.Circuit Gate n) : QCert.Op ℂ 2 n :=
  fun i j => (actions n).eval id w (fun k => if k = j then 1 else 0) i

theorem matrix_route (w : Circuit (Fin n)) : matrix (route w) = denote w := by
  unfold matrix denote QCert.Control.toMatrix
  rw [eval_route]
  funext i j
  apply congrArg (fun f => runCircuit w f i)
  funext k
  by_cases e : k = j <;> simp [e]

def theory : QCert.Minimality.PropPresentation Gate :=
  QCert.Placed.presentation (X := Letter) Gate.swap (fun _ => Equation) emit

theorem route_derivation {u v : Circuit (Fin n)} (h : Derivable u v) :
    theory.Proves n (route u) (route v) :=
  QCert.Placed.proves (X := Letter) Gate.swap (fun _ => Equation) emit h

/-- Arbitrary placements, with spectators. Both sides use only native gates
on adjacent wires, and the proof is a derivation in the translated PROP. -/
theorem complete {l : List (Fin n)} {t : Fin n} (hl : l.Nodup) (ht : t ∉ l)
    (u v : TargetWord)
    (h : matrix (route (u.compile l t)) = matrix (route (v.compile l t))) :
    theory.Proves n (route (u.compile l t)) (route (v.compile l t)) := by
  rw [matrix_route, matrix_route] at h
  exact route_derivation (theorem3_33_compiled hl ht u v h)

end Delorme.Placement
