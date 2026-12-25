import IUGregoryAnalyticCommitments
import Mathlib.Order.Filter.Pi
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Lean.Elab.Tactic.Omega

namespace InvariantsUniversality.GregoryFragment
open Set Filter Topology
open scoped Classical Topology

/-- Fixed-sided square probes are a neighborhood basis in the actual
enumeration × Baire space, despite independent finite row supports. -/
theorem exists_squareCylinder_inside {U : Set (ValueList×(ℕ→ℕ))}
    {x : ValueList} {w : ℕ→ℕ} (H : U∈𝓝 (x,w)) :
    ∃ b : ForbiddenCylinder,b.matches x w ∧
      ∀ y v,b.matches y v→(y,v)∈U := by
  rw [nhds_prod_eq] at H
  obtain ⟨A,hA,T,hT,sub⟩ := Filter.mem_prod_iff.mp H
  rw [nhds_pi] at hA hT
  obtain ⟨I,P,hP,hIP⟩ := Filter.mem_pi'.mp hA
  obtain ⟨K,V,hV,hKV⟩ := Filter.mem_pi'.mp hT
  have inner (i : {i // i ∈ I}) :
      ∃ (J : Finset ℕ) (Q : ℕ→Set Bool),
        (∀ j,Q j∈𝓝 (x i.val j)) ∧ (↑J : Set ℕ).pi Q⊆P i.val := by
    apply Filter.mem_pi'.mp
    rw [←nhds_pi]
    exact hP i.val
  choose J Q hQ hJQ using inner
  let rowCap : ℕ := I.sup id
  let colCap : ℕ := (Finset.univ : Finset {i // i∈I}).sup (fun i=>(J i).sup id)
  let witCap : ℕ := K.sup id
  let N := max rowCap (max colCap witCap) + 1
  let b : ForbiddenCylinder := ⟨N,fun i j=>x i.val j.val,fun i=>w i.val⟩
  have hRow {i : ℕ} (hi : i∈I) : i<N := by
    have this : i≤rowCap := Finset.le_sup (f:=id) hi
    have bound : rowCap≤max rowCap (max colCap witCap) := le_max_left _ _
    omega
  have hCol (i : {i // i∈I}) {j : ℕ} (hj : j∈J i) : j<N := by
    have this : j≤(J i).sup id := Finset.le_sup (f:=id) hj
    have more : (J i).sup id≤colCap := Finset.le_sup (f:=fun i=>(J i).sup id) (Finset.mem_univ i)
    have bound : colCap≤max rowCap (max colCap witCap) := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hWit {i : ℕ} (hi : i∈K) : i<N := by
    have this : i≤witCap := Finset.le_sup (f:=id) hi
    have bound : witCap≤max rowCap (max colCap witCap) := (le_max_right _ _).trans (le_max_right _ _)
    omega
  refine ⟨b,⟨fun _ _=>rfl,fun _=>rfl⟩,?_⟩
  intro y v hv
  apply sub
  refine ⟨hIP ?_,hKV ?_⟩
  · intro i hi
    let t : {i // i∈I} := ⟨i,hi⟩
    apply hJQ t
    intro j hj
    have r := hv.1 ⟨i,hRow hi⟩ ⟨j,hCol t hj⟩
    change y i j=x i j at r
    change y i j∈Q t j
    rw [r]
    exact mem_of_mem_nhds (hQ t j)
  · intro i hi
    have r := hv.2 ⟨i,hWit hi⟩
    change v i=w i at r
    change v i∈V i
    rw [r]
    exact mem_of_mem_nhds (hV i)

def closedForbiddenBank (S : Set (ValueList×(ℕ→ℕ))) : Set ForbiddenCylinder :=
  {b | ∀ x w,b.matches x w→(x,w)∉S}

theorem closedForbiddenBank_exact {S : Set (ValueList×(ℕ→ℕ))} (hS : IsClosed S)
    (x : ValueList) (w : ℕ→ℕ) :
    AvoidsForbidden (closedForbiddenBank S) x w ↔ (x,w)∈S := by
  constructor
  · intro h
    by_contra hNo
    obtain ⟨b,hb,yes⟩ := exists_squareCylinder_inside (hS.isOpen_compl.mem_nhds hNo)
    exact h b (fun y v e=>yes y v e) hb
  · intro h b hb hit
    exact hb x w hit h
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.closedForbiddenBank_exact

