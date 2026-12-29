import QCert.Circuit.Basic

/-! Place unary and binary gates on a finite register. Binary gates use a
ladder of adjacent swaps followed by its inverse. Neither gate direction
nor the width of the register is changed by the translation. -/

namespace QCert.Routing
variable {Gate : ℕ → Type} {n : ℕ}

def unary (g : Gate 1) : ∀ {n : ℕ} (i : ℕ), i < n → Gen Gate n
  | _+1, 0, _ => .gate1 g
  | _+1, i+1, h => .up (unary g i (by omega))

def adjacent (g : Gate 2) : ∀ {n : ℕ} (i : ℕ), i+1 < n → Gen Gate n
  | _+2, 0, _ => .gate2 g
  | _+2, i+1, h => .up (adjacent g i (by omega))

/-- The gap counts the idle wires strictly between the two operands. -/
def forward (σ g : Gate 2) (i : ℕ) : (gap : ℕ) → i+gap+1 < n → Circuit Gate n
  | 0, h => FreeMonoid.of (adjacent g i h)
  | k+1, h =>
    let s := FreeMonoid.of (adjacent (n := n) σ (i+k+1) (by omega))
    s * forward σ g i k (by omega) * s

def binary (σ g : Gate 2) (i j : Fin n) (h : i ≠ j) : Circuit Gate n :=
  if lt : i.val < j.val then forward σ g i.val (j.val-i.val-1) (by omega)
  else
    let s := forward (n := n) σ σ j.val (i.val-j.val-1) (by omega)
    s * forward σ g j.val (i.val-j.val-1) (by omega) * s

/-! Interpret an operator-order circuit using input-first actions. Each
primitive receives precisely its own wire addresses, including after shifts. -/
structure Actions (Gate : ℕ → Type) (I G : Type) where
  scalar : Gate 0 → G
  single : Gate 1 → I → G
  pair : Gate 2 → I → I → G
  triple : Gate 3 → I → I → I → G

namespace Actions
variable {I G : Type} (A : Actions Gate I G)

def read : ∀ {n}, (Fin n → I) → Gen Gate n → G
  | _, _, .gate0 g => A.scalar g
  | _, e, .gate1 g => A.single g (e 0)
  | _, e, .gate2 g => A.pair g (e 0) (e 1)
  | _, e, .gate3 g => A.triple g (e 0) (e 1) (e 2)
  | _, e, .up g => read (fun i => e i.succ) g

theorem read_unary : ∀ {n} (e : Fin n → I) (g : Gate 1) (i : ℕ) (h : i < n),
    A.read e (unary g i h) = A.single g (e ⟨i,h⟩)
  | _+1, _, _, 0, _ => rfl
  | _+1, e, g, i+1, h => read_unary (fun j => e j.succ) g i (by omega)

theorem read_adjacent : ∀ {n} (e : Fin n → I) (g : Gate 2) (i : ℕ) (h : i+1 < n),
    A.read e (adjacent g i h) = A.pair g (e ⟨i, by omega⟩) (e ⟨i+1,h⟩)
  | _+2, _, _, 0, _ => rfl
  | _+2, e, g, i+1, h => read_adjacent (fun j => e j.succ) g i (by omega)

variable [Monoid G]
open MulOpposite

def eval (e : Fin n → I) (w : Circuit Gate n) : G :=
  unop (FreeMonoid.lift (fun g => op (A.read e g)) w)

theorem eval_one (e : Fin n → I) : A.eval e 1 = 1 := by simp [eval]
theorem eval_mul (e : Fin n → I) (v w : Circuit Gate n) :
    A.eval e (v * w) = A.eval e w * A.eval e v := by
  simp [eval]
theorem eval_of (e : Fin n → I) (g : Gen Gate n) :
    A.eval e (FreeMonoid.of g) = A.read e g := by
  simp [eval]


/-- Swapping two wires relabels the operands of every binary gate. -/
def Covariant [DecidableEq I] (σ : Gate 2) : Prop :=
  ∀ {i j : I}, i ≠ j → ∀ (g : Gate 2) (a b : I),
    A.pair σ i j * A.pair g a b * A.pair σ i j =
      A.pair g (Equiv.swap i j a) (Equiv.swap i j b)

variable {σ : Gate 2} {B : Actions Gate (Fin n) G}

theorem eval_forward (law : B.Covariant σ) (g : Gate 2) (i k : ℕ) (h : i+k+1 < n) :
    B.eval id (forward σ g i k h) =
      B.pair g ⟨i, by omega⟩ ⟨i+k+1,h⟩ := by
  induction k with
  | zero => rw [forward, eval_of, read_adjacent]; rfl
  | succ k ih =>
    let a : Fin n := ⟨i, by omega⟩
    let b : Fin n := ⟨i+k+1, by omega⟩
    let c : Fin n := ⟨i+k+1+1, by omega⟩
    have ab : a ≠ b := by
      intro eq
      have bad := congrArg Fin.val eq
      dsimp [a, b] at bad
      omega
    have ac : a ≠ c := by
      intro eq
      have bad := congrArg Fin.val eq
      dsimp [a, c] at bad
      omega
    have bc : b ≠ c := by
      intro eq
      have bad := congrArg Fin.val eq
      dsimp [b, c] at bad
      omega
    simp only [forward, eval_mul, eval_of, read_adjacent, id_eq, ih]
    change B.pair σ b c * (B.pair g a b * B.pair σ b c) = B.pair g a c
    rw [← mul_assoc, law bc, Equiv.swap_apply_of_ne_of_ne ab ac, Equiv.swap_apply_left]

theorem eval_binary (law : B.Covariant σ) (g : Gate 2) (i j : Fin n) (h : i ≠ j) :
    B.eval id (binary σ g i j h) = B.pair g i j := by
  unfold binary
  split
  · rw [eval_forward law]
    exact congrArg (B.pair g i) (Fin.ext (by dsimp; omega))
  · simp only [eval_mul, eval_forward law]
    have e : (⟨j.val + (i.val-j.val-1) + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    rw [e, ← mul_assoc, law h.symm, Equiv.swap_apply_left, Equiv.swap_apply_right]

end Actions
end QCert.Routing
