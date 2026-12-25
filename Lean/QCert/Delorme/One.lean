import QCert.Delorme.Instance

noncomputable section
namespace Delorme
open scoped Real

def pGate (a : ℝ) : Mat₂ := cis a • (1 : Mat₂)

structure Triple (G : Type) where
  p : ℝ → G
  z : ℝ → G
  x : ℝ → G

variable {G : Type} [Monoid G]

inductive Word (A : Triple G) : G → Mat₂ → Prop
  | unit : Word A 1 1
  | p (a : ℝ) : Word A (A.p a) (pGate a)
  | z (a : ℝ) : Word A (A.z a) (zGate a)
  | x (a : ℝ) : Word A (A.x a) (xGate a)
  | mul {u v m n} : Word A u m → Word A v n → Word A (u * v) (m * n)

def Faithful (A : Triple G) : Prop :=
  ∀ {u v m}, Word A u m → Word A v m → u = v

structure SingleRules (A : Triple G) : Prop where
  pTurn : A.p (2 * π) = 1
  pAdd : ∀ a b, A.p a * A.p b = A.p (a + b)
  pz : ∀ a b, Commute (A.p a) (A.z b)
  px : ∀ a b, Commute (A.p a) (A.x b)
  zTurn : A.z (2 * π) = 1
  basis : ∃ h : G, h * h = 1 ∧ ∀ a, A.x a = h * A.z a * h
  convert : ∀ a b c,
    let q := euler a b c
    A.x a * A.z b * A.x c = A.p q.1 * A.z q.2.1 * A.x q.2.2.1 * A.z q.2.2.2

inductive Sectors (U V : Triple G) (g : ℝ → G) : G → Mat₂ → Mat₂ → Prop
  | unit : Sectors U V g 1 1 1
  | plain {u m} : Word U u m → Sectors U V g u m m
  | parity {v m} : Word V v m → Sectors U V g v m (xGate π * m * xGate π)
  | guard (a : ℝ) : Sectors U V g (g a) 1 (pGate a)
  | mul {u v m n r s} : Sectors U V g u m n → Sectors U V g v r s → Sectors U V g (u * v) (m * r) (n * s)

structure PairRules (U V : Triple G) (g : ℝ → G) : Prop where
  plain : Faithful U
  parity : Faithful V
  gZero : g 0 = 1
  gAdd : ∀ a b, g a * g b = g (a + b)
  gSame : ∀ {a b}, cis a = cis b → g a = g b
  gu : ∀ {u m}, Word U u m → ∀ a, Commute (g a) u
  gv : ∀ {v m}, Word V v m → ∀ a, Commute (g a) v
  vp : ∀ a, V.p a = U.p a
  vx : ∀ a, V.x a = U.x a
  zz : ∀ a b, Commute (V.z a) (U.z b)
  sign : g π * V.z π = U.z π

def Joint (U V : Triple G) (g : ℝ → G) : Prop :=
  ∀ {u v m n}, Sectors U V g u m n → Sectors U V g v m n → u = v

end Delorme
