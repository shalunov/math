module
public import SignedRank

@[expose] public section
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

def forget (s : State) : Register := ⟨s.X,s.rho⟩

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

omit [Fintype K] in
lemma menu_forget (g : K → State) : menu g = fun l => forget (market g l) := by
  funext l
  rcases l with d|c|k
  · rfl
  · cases c <;> rfl
  · rfl

lemma product_forget (s : L → State) (a : Counts L) :
    product (fun l => forget (s l)) a = forget (stockAt s a) := rfl

lemma implements_iff (X Y : State) (ε : ℝ) :
    Implements (forget X) (forget Y) ε ↔ Can X Y ε := by
  constructor
  · rintro ⟨J, f, M, Δ, hk, ht, hp, he, h⟩
    exact ⟨@Channel.mk X.X Y.X J f M hk ht, Δ, hp, he, h⟩
  · rintro ⟨Φ,Δ,hp,he,h⟩
    exact ⟨Φ.J,Φ.fj,Φ.K,Δ,Φ.localK,Φ.tp,hp,he,h⟩

omit [Fintype K] in
lemma allLengths_iff (g : K → State) (x y : Basket (Labels K)) :
    AllLengths (menu g) x y ↔ Flow (market g) x y := by
  classical
  rw [menu_forget]
  simp only [AllLengths,product_forget,implements_iff]
  constructor
  · rintro ⟨a,b,e,S,hS,ha,hb,he,h⟩
    exact ⟨a,b,e,⟨⟨S,fun n => (hS n).1⟩,ha⟩,⟨⟨S,fun n => (hS n).2⟩,hb⟩,he,h⟩
  · rintro ⟨a,b,e,⟨⟨A,hA⟩,ha⟩,⟨⟨B,hB⟩,hb⟩,he,h⟩
    exact ⟨a,b,e,A ∪ B,fun n => ⟨(hA n).trans Finset.subset_union_left,
      (hB n).trans Finset.subset_union_right⟩,ha,hb,he,h⟩

lemma contract_iff (g : K → State) (d : QuantumDim) : Contract g d ↔ SignedDeal g d := by
  simp only [Contract,SignedDeal,allLengths_iff]

/-- Even with unrestricted Bell and GHZ currencies, k additional states
represent at most k distinct purifications in reversible signed trades. -/
theorem mixed_catalogue_all_lengths (g : K → State) (d : I → QuantumDim)
    (hi : Function.Injective d) (h : ∀ i, Contract g (d i)) :
    Fintype.card I ≤ Fintype.card K := by
  exact signed_catalogue_rank g d hi (fun i => (contract_iff g _).mp (h i))

/-- No fixed finite list, even of mixed states, represents all dimensions. -/
theorem no_finite_signed_catalogue (g : K → State) :
    ¬ ∀ d, Contract g d := by
  intro h
  exact Signed.no_finite_signed_catalogue g (fun d => (contract_iff _ _).mp (h d))
end Signed.Operational
end
