module
public import OrbitDeltaLowerSemicontinuousExact
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Topology.MetricSpace.CantorScheme

@[expose] public section
open Set Function TopologicalSpace
open scoped Topology Classical
universe u v
namespace IU.CompactDynamics
noncomputable section

def ColorSmall {X : Type u} (R : X → X → Prop) (S : Set X) : Prop :=
  ∃ c : X → ℕ, ∀ x ∈ S, ∀ y ∈ S, R x y → c x ≠ c y

theorem colorSmall_of_independent {X : Type u} {R : X → X → Prop} {S : Set X}
    (h : ∀ x ∈ S, ∀ y ∈ S, ¬R x y) : ColorSmall R S :=
  ⟨fun _ => 0,fun x hx y hy hz => (h x hx y hy hz).elim⟩

theorem ColorSmall.mono {X : Type u} {R : X → X → Prop} {S T : Set X}
    (h : ColorSmall R T) (hST : S ⊆ T) : ColorSmall R S := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun _ hx _ hy => hc _ (hST hx) _ (hST hy)⟩

theorem colorSmall_iUnion {X : Type u} {I : Type v} [Countable I] {R : X → X → Prop}
    (A : I → Set X) (hA : ∀ i, ColorSmall R (A i)) : ColorSmall R (⋃ i, A i) := by
  let _ : Encodable I := Encodable.ofCountable I
  choose c hc using hA
  let f (x : X) :=
    if hx : ∃ i, x ∈ A i then Nat.pair (Encodable.encode hx.choose) (c hx.choose x) else 0
  refine ⟨f,?_⟩
  intro x hx y hy hR he
  have hx' := Set.mem_iUnion.mp hx
  have hy' := Set.mem_iUnion.mp hy
  simp only [f,dite_eq_left hx',dite_eq_left hy',Nat.pair_eq_pair] at he
  have hij := Encodable.encode_injective he.1
  have hu := hc hx'.choose x hx'.choose_spec y (hij.symm ▸ hy'.choose_spec) hR
  exact hu (hij.symm ▸ he.2)

theorem ColorSmall.union {X : Type u} {R : X → X → Prop} {S T : Set X}
    (hs : ColorSmall R S) (ht : ColorSmall R T) : ColorSmall R (S ∪ T) := by
  let A (b : Bool) := if b then S else T
  have hA (b : Bool) : ColorSmall R (A b) := by cases b <;> assumption
  refine (colorSmall_iUnion A hA).mono ?_
  rintro x (hx | hx)
  · exact Set.mem_iUnion.mpr ⟨true,hx⟩
  · exact Set.mem_iUnion.mpr ⟨false,hx⟩

variable {X : Type u} [TopologicalSpace X] [SecondCountableTopology X]

abbrev SmallOpenBasis (R : X → X → Prop) := {U : Set X // U ∈ countableBasis X ∧ ColorSmall R U}

def smallOpen (R : X → X → Prop) : Set X := ⋃ U : SmallOpenBasis R, U.val

theorem smallOpen_isOpen (R : X → X → Prop) : IsOpen (smallOpen R) :=
  isOpen_iUnion fun U : SmallOpenBasis R => isOpen_of_mem_countableBasis U.property.1

theorem colorSmall_smallOpen (R : X → X → Prop) : ColorSmall R (smallOpen R) := by
  have hc : Countable (SmallOpenBasis R) :=
    ((countable_countableBasis X).mono (fun _ h => h.1)).to_subtype
  exact colorSmall_iUnion Subtype.val fun U : SmallOpenBasis R => U.property.2

theorem smallOpen_contains (R : X → X → Prop) {U : Set X} (hO : IsOpen U)
    (hU : ColorSmall R U) : U ⊆ smallOpen R := by
  intro x hx
  obtain ⟨B,hB,hxB,hBU⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx hO
  exact Set.mem_iUnion.mpr ⟨⟨B,hB,hU.mono hBU⟩,hxB⟩

def graphRemainder (R : X → X → Prop) : Set X := (smallOpen R)ᶜ

theorem graphRemainder_isClosed (R : X → X → Prop) : IsClosed (graphRemainder R) :=
  (smallOpen_isOpen R).isClosed_compl

theorem graphRemainder_nonempty (R : X → X → Prop) (h : ¬ColorSmall R Set.univ) :
    (graphRemainder R).Nonempty := by
  by_contra hh
  apply h
  refine (colorSmall_smallOpen R).mono ?_
  intro x _
  by_contra hx
  exact hh ⟨x,hx⟩

theorem graphRemainder_patch_has_edge (R : X → X → Prop)
    {V : Set (graphRemainder R)} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ x ∈ V, ∃ y ∈ V, R x.val y.val := by
  obtain ⟨U,hU,rfl⟩ := isOpen_induced_iff.mp hV
  obtain ⟨z,hz⟩ := hne
  by_contra hh
  have hI : ColorSmall R (U ∩ graphRemainder R) := by
    apply colorSmall_of_independent
    intro x hx y hy he
    exact hh ⟨⟨x,hx.2⟩,hx.1,⟨y,hy.2⟩,hy.1,he⟩
  have hSmall : ColorSmall R U := by
    refine ((colorSmall_smallOpen R).union hI).mono ?_
    intro x hx
    by_cases hb : x ∈ smallOpen R
    · exact Or.inl hb
    · exact Or.inr ⟨hx,hb⟩
  exact z.property (smallOpen_contains R hU hSmall hz)

#print axioms graphRemainder_patch_has_edge
end
end IU.CompactDynamics
