module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push

@[expose] public section

/-! # No finite set reversibly generates tripartite pure-state entanglement -/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace MREGS

variable {U V C E J : Type} [Fintype U] [Fintype V] [Fintype C] [Fintype E] [Fintype J]

abbrev Mat (U V : Type) := Matrix U V ℂ
abbrev Op (U : Type) := Mat U U

def tr (M : Op U) : ℝ := (trace M).re
def hs (X : Mat U C) : ℝ := tr (X * Xᴴ)

end MREGS
end

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace MREGS
section Tensor

variable {I : Type} [Fintype I] [DecidableEq I]
    {A B C D F G : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    [∀ i, Fintype (D i)] [∀ i, Fintype (F i)] [∀ i, Fintype (G i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (C i)]
    [∀ i, DecidableEq (D i)] [∀ i, DecidableEq (F i)] [∀ i, DecidableEq (G i)]

abbrev Ax (A : I → Type) := (i : I) → A i
abbrev Pair (A B : I → Type) := (i : I) → (A i × B i)
def weave (A B : I → Type) : (Ax A × Ax B) ≃ Pair A B where
  toFun x i := (x.1 i, x.2 i)
  invFun f := (fun i => (f i).1, fun i => (f i).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Tensor of a heterogeneous finite collection of matrices. -/
def kron (X : ∀ i, Mat (A i) (B i)) : Mat (Ax A) (Ax B) :=
  Matrix.of fun x y => ∏ i, X i (x i) (y i)

/-- Tensor of tripartite vectors in AB-by-C coefficient convention. -/
def tk (X : ∀ i, Mat (A i × B i) (C i)) : Mat (Ax A × Ax B) (Ax C) :=
  (kron X).submatrix (weave A B) id

end Tensor

section
variable {A : Type} [DecidableEq A]
/-- Real-coefficient permutation matrices in row-index convention. -/
def pm (f : A → A) : Op A := Matrix.of fun i j => if f i = j then 1 else 0
end

def sw (A : Type) [DecidableEq A] : Op (A × A) := pm Prod.swap
def anti (A : Type) [DecidableEq A] : Op (A × A) := (1/2 : ℝ) • (1 - sw A)
def rD (d : ℕ) : ℝ := (d : ℝ) * (d - 1) / 2
abbrev Dim (d : ℕ) := Fin d × Fin d

/-- Canonical purification. At C, the normalized antisymmetric vectors
indexed by i<j provide the rD d orthonormal Schmidt labels. -/
def omega (d : ℕ) : Op (Dim d) := Real.sqrt (rD d)⁻¹ • anti (Fin d)

abbrev Party (d n : ℕ) := Fin n → Fin d
abbrev Tags (d n : ℕ) := Fin n → Dim d
def target (d n : ℕ) : Mat (Party d n × Party d n) (Tags d n) :=
  tk (fun _ : Fin n => omega d)

section
open Real Filter
open scoped Topology
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The integer sequences in the two directions need only have the
same limiting exchange rates. -/
def Rates (m : ℕ → I → ℕ) (x : I → ℝ) : Prop :=
  ∀ i, Tendsto (fun n : ℕ => (m n i : ℝ) / n) atTop (𝓝 (x i))

abbrev Site (m : I → ℕ) := Σ i, Fin (m i)
abbrev Registers (m : I → ℕ) (A : I → Type) := (i : Site m) → A i.1

variable {A B C : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (C i)]

/-- The tensor product over all resources, with all registers of
each party grouped. Local operations need not factor across copies. -/
def stock (X : ∀ i, Mat (A i × B i) (C i)) (m : ℕ → I → ℕ) (n : ℕ) :
    Mat (Registers (m n) A × Registers (m n) B) (Registers (m n) C) :=
  tk (fun j : Site (m n) => X j.1)
end

end MREGS
end

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace MREGS
open Real Filter
open scoped Topology

section Physical

variable {U V C D J : Type} [Fintype U] [Fintype V] [Fintype C] [Fintype D]
    [Fintype J] [DecidableEq U] [DecidableEq C]

/-- A pure wave function, flattened in the product basis. -/
def ket (X : Mat U C) : Mat (U × C) Unit := Matrix.of fun p _ => X p.1 p.2

/-- The full pure-state density matrix. -/
def dm (X : Mat U C) : Op (U × C) := ket X * (ket X)ᴴ

/-- Normalization of a trace-preserving channel on a physical input space. -/
def TP (K : J → Mat V U) : Prop := (∑ j, (K j)ᴴ * K j) = 1

/-- Channel action on a density matrix. -/
def operate (K : J → Mat V U) (ρ : Op U) : Op V :=
  ∑ j, K j * ρ * (K j)ᴴ

end Physical

section Direct
variable {A B C D F G J : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype F] [Fintype G] [Fintype J]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Physical, untransposed factors for all three parties. -/
def triK (R : J → Mat F A) (W : J → Mat G B) (H : J → Mat D C) (j : J) :
    Mat ((F × G) × D) ((A × B) × C) :=
  (R j ⊗ₖ W j) ⊗ₖ H j

def ChannelBound (X : Mat (A × B) C) (Y : Mat (F × G) D) (r : ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] (R : J → Mat F A) (W : J → Mat G B) (H : J → Mat D C),
    TP (triK R W H) → tr (dm Y * operate (triK R W H) (dm X)) ≤ r

end Direct

section Gifts
variable {A B C D F G E L M J : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype F] [Fintype G] [Fintype J] [Fintype E] [Fintype L] [Fintype M]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [DecidableEq E] [DecidableEq L] [DecidableEq M]

/-- The input order is original state, then assistance. Each laboratory
has arbitrary joint access to its original and additional registers. -/
def extendedK (R : J → Mat F (A × E)) (W : J → Mat G (B × L)) (H : J → Mat D (C × M))
    (j : J) : Mat ((F × G) × D) (((A × B) × C) × ((E × L) × M)) :=
  (triK R W H j).submatrix id fun p =>
    (((p.1.1.1,p.2.1.1),(p.1.1.2,p.2.1.2)),(p.1.2,p.2.2))

/-- Squared fidelity with any (possibly mixed, entangled) extra input of
total Hilbert dimension at most b. -/
def AssistedBound (X : Mat (A × B) C) (Y : Mat (F × G) D) (b r : ℝ) : Prop :=
  ∀ (E L M : Type) [Fintype E] [Fintype L] [Fintype M]
    [DecidableEq E] [DecidableEq L] [DecidableEq M],
    (Fintype.card ((E × L) × M) : ℝ) ≤ b →
    ∀ σ : Op ((E × L) × M), σ.PosSemidef → tr σ = 1 →
    ∀ (J : Type) [Fintype J] (R : J → Mat F (A × E)) (W : J → Mat G (B × L))
      (H : J → Mat D (C × M)), TP (extendedK R W H) →
      tr (dm Y * operate (extendedK R W H) (dm X ⊗ₖ σ)) ≤ r

end Gifts

section Robust

variable {A B C D F G : ℕ → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    [∀ i, Fintype (D i)] [∀ i, Fintype (F i)] [∀ i, Fintype (G i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (C i)]

/-- A single positive exponent works both for fidelity decay and for
the permitted growth of the ancillary Hilbert-space dimension. -/
def RobustDecay (X : ∀ n, Mat (A n × B n) (C n))
    (Y : ∀ n, Mat (F n × G n) (D n)) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop,
    ChannelBound (X n) (Y n) ((2:ℝ)^(-γ*n)) ∧
    AssistedBound (X n) (Y n) ((2:ℝ)^(γ*n)) ((2:ℝ)^(-γ*n))

end Robust

variable {I : Type} [Fintype I] [DecidableEq I] {A B C : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (C i)]

/-- The physical channel formulation of the theorem, including assistance. -/
theorem no_finite_mregs_with_assistance
    (X : ∀ i, Mat (A i × B i) (C i)) (hX : ∀ i, hs (X i) = 1) :
    ∀ᶠ d : ℕ in atTop, 2 ≤ d ∧
      ∀ (x : I → ℝ) (m₁ m₂ : ℕ → I → ℕ), Rates m₁ x → Rates m₂ x →
        RobustDecay (stock X m₁) (target d) ∨ RobustDecay (target d) (stock X m₂) := by
  sorry

end MREGS
end
