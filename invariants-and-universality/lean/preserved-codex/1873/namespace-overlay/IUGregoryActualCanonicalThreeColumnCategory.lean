import IUGregoryExactCategoryBlockTransitivityStock
import IUGregoryFragmentRecords
import Mathlib.Order.Filter.Pi
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.Constructions.Polish.Basic

namespace InvariantsUniversality.GregoryFragment
open Set Function Filter Topology MeasureTheory
open InvariantsUniversality.Chapter4.Interval1873Gregory
open scoped Classical Topology

/-- The actual array topology has a finite row-prefix basis:
at finitely many rows restrict the row to a genuine open set. -/
theorem actual_array_open_prefix_box (U : Set ValueList) (o : IsOpen U) {x : ValueList}
    (hx : x ∈ U) :
    ∃ n : ℕ, ∃ V : Fin n → Set Cantor,
      (∀ i,IsOpen (V i) ∧ x i.val ∈ V i) ∧
      ∀ y : ValueList,(∀ i : Fin n,y i.val ∈ V i) → y∈U := by
  have h := o.mem_nhds hx
  rw [nhds_pi] at h
  obtain ⟨I,Q,hQ,hI⟩ := Filter.mem_pi'.mp h
  let n := I.sup id + 1
  have ltN {i : ℕ} (hi : i ∈ I) : i < n :=
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have chosen (i : ℕ) : ∃ A ⊆ Q i,IsOpen A ∧ x i ∈ A := mem_nhds_iff.mp (hQ i)
  choose A hSub hOpen hIn using chosen
  exact ⟨n,fun i => A i.val,fun i => ⟨hOpen i.val,hIn i.val⟩,fun y hy =>
    hI (fun i hi => hSub i (hy ⟨i,ltN hi⟩))⟩

def actualArrayBlockSwap (m : ℕ) : ValueList ≃ₜ ValueList where
  toEquiv :=
    ⟨fun q i => q (blockSwap m i), fun q i => q (blockSwap m i),
      fun q => funext fun i => congrArg q ((blockSwap_involutive m) i),
      fun q => funext fun i => congrArg q ((blockSwap_involutive m) i)⟩
  continuous_toFun := continuous_pi fun i => continuous_apply (blockSwap m i)
  continuous_invFun := continuous_pi fun i => continuous_apply (blockSwap m i)

theorem actualArrayBlockSwap_reads (m : ℕ) (z : ValueList) (i : ℕ) :
    actualArrayBlockSwap m z i = z (blockSwap m i) := rfl

/-- Swapping two physical blocks whose lengths are multiples of three
is already topologically transitive, while leaving each of the three
columns unchanged up to reordering. -/
theorem actualThreeColumnBlockSwaps_transitive
    (U V : Set ValueList) (oU : IsOpen U) (oV : IsOpen V) (nU : U.Nonempty) (nV : V.Nonempty) :
    ∃ F ∈ range (fun k : ℕ => actualArrayBlockSwap (3*k)),∃ z ∈ U,F z∈V := by
  obtain ⟨x,hx⟩ := nU
  obtain ⟨y,hy⟩ := nV
  obtain ⟨n,A,hA,insideA⟩ := actual_array_open_prefix_box U oU hx
  obtain ⟨m,B,hB,insideB⟩ := actual_array_open_prefix_box V oV hy
  let k := max n m + 1
  let L := 3*k
  have nL : n ≤ L := by
    have h := le_max_left n m
    omega
  have mL : m ≤ L := by
    have h := le_max_right n m
    omega
  let z (i : ℕ) := if i < L then x i else y (i-L)
  refine ⟨actualArrayBlockSwap L,⟨k,rfl⟩,z,insideA z ?_,insideB _ ?_⟩
  · intro i
    simpa only [z,ite_eq_left (i.isLt.trans_le nL)] using (hA i).2
  · intro i
    have ib : i.val < L := i.isLt.trans_le mL
    have e : blockSwap L i.val = i.val+L := by
      change blockSwapFun L i.val = _
      rw [blockSwapFun,ite_eq_left ib]
    have no : ¬ i.val+L < L := by omega
    have d : i.val+L-L = i.val := by omega
    rw [actualArrayBlockSwap_reads,e]
    change (if i.val+L<L then x (i.val+L) else y (i.val+L-L))∈B i
    rw [ite_eq_right no,d]
    exact (hB i).2

theorem actual_residual_bool_on_three_column_invariant
    (color : ValueList → Bool) (mc : Measurable color)
    (ic : ∀ n z,color (actualArrayBlockSwap (3*n) z) = color z) :
    ∃ k : Bool,{z | color z = k} ∈ residual ValueList := by
  let S : Set ValueList := {z | color z = true}
  have mS : MeasurableSet S := mc (measurableSet_singleton true)
  have inv : ∀ F∈range (fun n : ℕ => actualArrayBlockSwap (3*n)),∀ z,F z∈S ↔ z∈S := by
    rintro _ ⟨n,rfl⟩ z
    change color (actualArrayBlockSwap (3*n) z) = true ↔ color z = true
    rw [ic]
  rcases residualDichotomy_of_transitive S mS.baireMeasurableSet _ inv
    actualThreeColumnBlockSwaps_transitive with yes | no
  · exact ⟨true,yes⟩
  · refine ⟨false,Filter.mem_of_superset no ?_⟩
    intro z hz
    change ¬ color z = true at hz
    cases e : color z with
    | false => exact e
    | true => exact (hz e).elim

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_array_open_prefix_box
#print axioms InvariantsUniversality.GregoryFragment.actual_residual_bool_on_three_column_invariant
