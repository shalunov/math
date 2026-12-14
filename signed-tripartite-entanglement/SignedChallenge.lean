module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Finsupp.Order
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace MREGS

variable {U C : Type} [Fintype U] [Fintype C]
/-- Rectangular matrix over the complex numbers. -/
abbrev Mat (U V : Type) := Matrix U V ℂ
/-- An operator on a finite register. -/
abbrev Op (U : Type) := Mat U U
/-- Real part of the trace, equal to the trace on Hermitian operators. -/
def tr (M : Op U) : ℝ := (trace M).re
/-- Read a bipartite coefficient matrix as a vector. -/
def ket (X : Mat U C) : Mat (U × C) Unit := Matrix.of fun p _ => X p.1 p.2
/-- Outer product of the vector with itself. -/
def dm (X : Mat U C) : Op (U × C) := ket X * (ket X)ᴴ

/-- Permutation matrix, in row-index convention. -/
def pm {A : Type} [DecidableEq A] (f : A → A) : Op A := Matrix.of fun i j => if f i = j then 1 else 0
/-- Swap the two registers. -/
def sw (A : Type) [DecidableEq A] : Op (A × A) := pm Prod.swap
/-- Orthogonal projector onto the antisymmetric subspace. -/
def anti (A : Type) [DecidableEq A] : Op (A × A) := (1/2 : ℝ) • (1 - sw A)
/-- Rank of the antisymmetric projector. -/
def rD (d : ℕ) : ℝ := (d : ℝ) * (d - 1) / 2
/-- Labels of an ordered pair of d-dimensional registers. -/
abbrev Dim (d : ℕ) := Fin d × Fin d
/-- The normalized antisymmetric projector as an AB-by-C coefficient matrix.
Charlie has d² coordinates, with support the antisymmetric subspace. -/
def omega (d : ℕ) : Op (Dim d) := Real.sqrt (rD d)⁻¹ • anti (Fin d)

end MREGS
open MREGS Finsupp
namespace Signed
/-- Finite bases of the registers held by Alice, Bob and Charlie. -/
structure Labs where
  A : Type
  B : Type
  C : Type
  [fA : Fintype A]
  [fB : Fintype B]
  [fC : Fintype C]
  [dA : DecidableEq A]
  [dB : DecidableEq B]
  [dC : DecidableEq C]
attribute [instance] Labs.fA Labs.fB Labs.fC Labs.dA Labs.dB Labs.dC

/-- Computational basis of the whole system. -/
abbrev Labs.H (X : Labs) := (X.A × X.B) × X.C

/-- Normalized state, not necessarily pure. -/
structure State where
  X : Labs
  rho : Op X.H
  pos : rho.PosSemidef
  norm : tr rho = 1


variable {T : Type*}
/-- Finitely supported real vector of rates. -/
abbrev Basket (L : Type*) := L →₀ ℝ
/-- One unit of a single resource. -/
abbrev item (i : T) : Basket T := single i 1
section
variable {L : Type}
/-- Nonnegative whole-copy counts at a finite block length. -/
abbrev Counts (L : Type) := L →₀ ℕ

/-- One slot for each copy of a resource actually used. -/
abbrev Slot (a : Counts L) := Σ i, Fin (a i)

/-- Reindex by the finite support of the counts. -/
def slotEquiv (a : Counts L) : Slot a ≃ (Σ i : a.support, Fin (a i.val)) where
  toFun x := ⟨⟨x.1,Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) x.2.isLt))⟩,x.2⟩
  invFun x := ⟨x.1.val,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (a : Counts L) : Fintype (Slot a) :=
  Fintype.ofEquiv _ (slotEquiv a).symm
instance (a : Counts L) : DecidableEq (Slot a) := Classical.typeDecidableEq _

end

/-- Dimension of a register as a real number. -/
def vol (A : Type) [Fintype A] := (Fintype.card A : ℝ)
/-- Divide the columns of an isometry by the square root of the number of columns. -/
def normalize {A B C : Type} [Fintype C] (V : Mat (A × B) C) := Real.sqrt (vol C)⁻¹ • V

/-- Unnormalized three-party GHZ vector. -/
def GH (d : ℕ) : Mat (Dim d) (Fin d) :=
  Matrix.of fun p i => if p = (i,i) then 1 else 0

/-- Unnormalized Alice-Charlie pair. -/
def AC (d : ℕ) : Mat (Fin d × Unit) (Fin d) :=
  Matrix.of fun p i => if p.1 = i then 1 else 0

/-- Unnormalized Bob-Charlie pair. -/
def BC (d : ℕ) : Mat (Unit × Fin d) (Fin d) :=
  Matrix.of fun p i => if p.2 = i then 1 else 0

/-- Unnormalized Alice-Bob pair. -/
def AB (d : ℕ) : Mat (Dim d) Unit :=
  Matrix.of fun p _ => if p.1 = p.2 then 1 else 0

/-- Normalized Alice-Bob maximally entangled vector of rank d. -/
def bell (d : ℕ) := Real.sqrt (d:ℝ)⁻¹ • AB d
/-- Nontrivial rank for pair and GHZ resources. -/
abbrev RankDim := {d : ℕ // 2 ≤ d}
/-- Dimension parameter for the independent family. -/
abbrev QuantumDim := {d : ℕ // 3 ≤ d}
/-- All three maximally entangled pair placements and the GHZ resource of every rank. -/
inductive Currency
  | ab : RankDim → Currency
  | ac : RankDim → Currency
  | bc : RankDim → Currency
  | ghz : RankDim → Currency

/-- Separate labels for purifications, currencies and the arbitrary catalogue. -/
abbrev Labels (K : Type) := QuantumDim ⊕ Currency ⊕ K
variable {K : Type}


/-- Label for the canonical purification in dimension d. -/
abbrev specific (d : QuantumDim) : Labels K := .inl d
/-- Label for a Bell or GHZ resource. -/
abbrev liquid (c : Currency) : Labels K := .inr (.inl c)
/-- Label for a catalogue entry. -/
abbrev other (k : K) : Labels K := .inr (.inr k)


variable [Fintype K]
/-- Embed a signed finite family of currency rates. -/
def liquidBasket (K : Type) (u : Basket Currency) : Basket (Labels K) :=
  ∑ c ∈ u.support, (u c) • item (liquid c)

/-- Embed arbitrary signed rates on the finite additional catalogue. -/
def otherBasket (v : K → ℝ) : Basket (Labels K) :=
  ∑ k, v k • item (other k)


end Signed
end

/-! # Explicit operational interface for the signed entanglement theorem

The three laboratories each hold their entire collection of local registers.
The witnesses are trace-preserving separable maps on those complete registers.
In particular the joint error, not just each marginal error, tends to zero
through all integer block lengths. A catalogue state may be mixed.
-/

open Matrix MREGS Finsupp Filter
open scoped MatrixOrder ComplexOrder Kronecker Topology
noncomputable section
namespace Signed.Operational

/-- A register layout and matrix. The arbitrary catalogue entries are supplied
as normalized density operators; the remaining entries are explicit formulae. -/
structure Register where
  X : Labs
  rho : Op X.H

/-- Keep the layout and matrix of a normalized state. -/
def forget (s : State) : Register := ⟨s.X,s.rho⟩

/-- Read an AB-by-C coefficient matrix as a pure-state density matrix. -/
def vector {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (X : Mat (A × B) C) : Register where
  X := { A := A, B := B, C := C }
  rho := dm X

variable {K I L : Type}

/-- The antisymmetric purifications (left), Bell and GHZ resources (middle)
and a fixed but arbitrary additional catalogue (right). -/
def menu (g : K → State) : Labels K → Register
  | .inl d => vector (omega d.val)
  | .inr (.inl (.ab d)) => vector (bell d.val)
  | .inr (.inl (.ac d)) => vector (normalize (AC d.val))
  | .inr (.inl (.bc d)) => vector (normalize (BC d.val))
  | .inr (.inl (.ghz d)) => vector (normalize (GH d.val))
  | .inr (.inr k) => forget (g k)

/-- Entire tensor product, regrouped by laboratory. -/
def product (s : L → Register) (a : Counts L) : Register where
  X := {
    A := (i : Slot a) → (s i.1).X.A
    B := (i : Slot a) → (s i.1).X.B
    C := (i : Slot a) → (s i.1).X.C }
  rho := Matrix.of fun u v =>
    ∏ i : Slot a, (s i.1).rho ((u.1.1 i,u.1.2 i),u.2 i)
         ((v.1.1 i,v.1.2 i),v.2 i)

/-- No postselection. The positive trace correction is the variational
form of the trace-distance bound between normalized states. -/
def Implements (X Y : Register) (ε : ℝ) : Prop :=
  ∃ (J : Type) (f : Fintype J) (M : J → Mat Y.X.H X.X.H) (Δ : Op Y.X.H),
    letI : Fintype J := f
    (∀ j, ∃ (A : Mat Y.X.A X.X.A) (B : Mat Y.X.B X.X.B) (C : Mat Y.X.C X.X.C),
      M j = (A ⊗ₖ B) ⊗ₖ C) ∧
    (∑ j, (M j)ᴴ * M j) = 1 ∧
    Δ.PosSemidef ∧ tr Δ ≤ ε ∧ Y.rho ≤ (∑ j, M j * X.rho * (M j)ᴴ) + Δ

/-- Counts can be rounded independently in either direction, on any finite
set of labels. The proof allows no independent external gift. -/
def AllLengths (s : L → Register) (x y : Basket L) : Prop :=
  ∃ (a b : ℕ → Counts L) (e : ℕ → ℝ) (S : Finset L),
    (∀ n, (a n).support ⊆ S ∧ (b n).support ⊆ S) ∧
    (∀ i, Tendsto (fun n => (a n i : ℝ) / n) atTop (𝓝 (x i))) ∧
    (∀ i, Tendsto (fun n => (b n i : ℝ) / n) atTop (𝓝 (y i))) ∧
    Tendsto e atTop (𝓝 0) ∧
    ∀ n, Implements (product s (a n)) (product s (b n)) (e n)

variable [Fintype K] [Fintype I]

/-- One net copy of the chosen purification, exchanged for real amounts of
the additional catalogue and Bell/GHZ resources. The same positive stock
may occur on both sides. -/
def Contract (g : K → State) (d : QuantumDim) : Prop :=
  ∃ (u : Basket Currency) (v : K → ℝ) (x y : Basket (Labels K)),
    x-y = item (specific d) - (liquidBasket K u + otherBasket v) ∧
    AllLengths (menu g) x y ∧ AllLengths (menu g) y x

/-- Even with unrestricted Bell and GHZ currencies, k additional states
represent at most k distinct purifications in reversible signed trades. -/
theorem mixed_catalogue_all_lengths (g : K → State) (d : I → QuantumDim)
    (hi : Function.Injective d) (h : ∀ i, Contract g (d i)) :
    Fintype.card I ≤ Fintype.card K := by sorry

/-- No fixed finite list, even of mixed states, represents all dimensions. -/
theorem no_finite_signed_catalogue (g : K → State) :
    ¬ ∀ d, Contract g d := by sorry
end Signed.Operational
end
