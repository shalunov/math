module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Mul
@[expose] public section
noncomputable section
namespace EAC
variable {n k d : ℕ} {ι α : Type}

abbrev Vec (n : ℕ) := Fin n → ℂ
abbrev Row (n : ℕ) := Fin n → ℤ
abbrev Rows (k n : ℕ) := Matrix (Fin k) (Fin n) ℤ
abbrev Point (n : ℕ) := Vec n × Vec n
def Torus (y : Vec n) : Prop := ∀ i, y i ≠ 0
def expo (x : Vec n) : Vec n := fun i => Complex.exp (x i)
def lin (a : Row n) (x : Vec n) := ∑ i, (a i : ℂ) * x i
def chi (a : Row n) (y : Vec n) := ∏ i, y i ^ a i
def addMap (A : Rows k n) (x : Vec n) : Vec k := fun i => lin (A i) x
def monMap (A : Rows k n) (y : Vec n) : Vec k := fun i => chi (A i) y
def pairMap (A : Rows k n) (p : Point n) : Point k := (addMap A p.1, monMap A p.2)
def graph (x : Vec n) : Point n := (x, expo x)

/-- Complex polynomial functions, given by the generating operations. -/
inductive Poly : ((ι → ℂ) → ℂ) → Prop
  | c (z : ℂ) : Poly (fun _ => z)
  | x (i : ι) : Poly (fun p => p i)
  | add {f g} : Poly f → Poly g → Poly (fun p => f p + g p)
  | mul {f g} : Poly f → Poly g → Poly (fun p => f p * g p)

abbrev Coord (n : ℕ) := Fin n ⊕ Fin n
def coords (p : Point n) : Coord n → ℂ := Sum.elim p.1 p.2

/-- Relative Zariski closedness inside the open torus chart.
    Clearing Laurent denominators leaves just polynomial tests. -/
def ClosedG (V : Set (Point n)) : Prop :=
  (∀ p ∈ V, Torus p.2) ∧ ∀ p : Point n, Torus p.2 →
    (∀ f, Poly f → (∀ q ∈ V, f (coords q) = 0) → f (coords p) = 0) → p ∈ V

/-- Nonempty with prime vanishing ideal. -/
def Irred (V : Set (Point n)) : Prop :=
  V.Nonempty ∧ ∀ f g, Poly f → Poly g →
    (∀ p ∈ V, f (coords p) * g (coords p) = 0) →
    (∀ p ∈ V, f (coords p) = 0) ∨ (∀ p ∈ V, g (coords p) = 0)

def Free (V : Set (Point n)) : Prop :=
  ∀ a : Row n, a ≠ 0 → ∀ c : ℂ,
    (∃ p ∈ V, lin a p.1 ≠ c) ∧ (∃ p ∈ V, chi a p.2 ≠ c)

/-- Full row rank over ℂ. For integral matrices this tests the same nonzero minors as over ℚ. -/
def Indep (A : Rows k n) : Prop :=
  Function.Surjective (addMap A)

def Dominant (V : Set α) (X : α → Vec d) : Prop :=
  ∀ f, Poly f → (∀ p ∈ V, f (X p) = 0) → ∀ t, f t = 0

/-- Coordinate-projection definition of dimension lower bounds.
    The d selected coordinates are algebraically independent. -/
def AtLeast (V : Set α) (X : α → ι → ℂ) (d : ℕ) : Prop :=
  ∃ s : Fin d ↪ ι, Dominant V (fun p i => X p (s i))

def ProjectDim (V : Set (Point n)) (A : Rows k n) (d : ℕ) :=
  AtLeast V (fun p => coords (pairMap A p)) d

def Rotund (V : Set (Point n)) : Prop :=
  ∀ k, 0 < k → k ≤ n → ∀ A : Rows k n, Indep A → ProjectDim V A k

def Hyp (V : Set (Point n)) : Prop :=
  ClosedG V ∧ Irred V ∧ Free V ∧ Rotund V

def ExistenceTarget : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ V : Set (Point n), Hyp V →
    ¬ AtLeast V Prod.fst 3 → ∃ x, graph x ∈ V

/-- Theorem 1(i): exponential-algebraic closedness over additive surfaces. -/
theorem surface_exponential_algebraic_closedness : ExistenceTarget := by
  sorry

end EAC
end
end
