import IUPrintedBoundaryClosedNullIdealStock

namespace InvariantsUniversality.Chapter4.Eggleston
open Set Filter Topology MeasureTheory MeasurableSpace ProbabilityTheory Function
open JPCube (fairHaar)
open scoped Classical Topology ProbabilityTheory ENNReal
noncomputable section

theorem boundarySentinel_joint_isClopen {f : Cantor→Bool} (hf : Continuous f) (n : ℕ) :
    IsClopen {p : Cantor×Cantor | p.2∈boundarySentinel n (f p.1)} := by
  have e : {p : Cantor×Cantor | p.2∈boundarySentinel n (f p.1)} =
      ⋂ i : Fin (boundaryBlockLength n),{p : Cantor×Cantor |
        p.2 (boundaryBlockStart n+i.val)=f p.1} := by
    ext p
    exact ⟨fun h=>mem_iInter.mpr (congrFun h),fun h=>funext fun i=>mem_iInter.mp h i⟩
  rw [e]
  have cl (i : Fin (boundaryBlockLength n)) :
      IsClopen {p : Cantor×Cantor | p.2 (boundaryBlockStart n+i.val)=f p.1} := by
    let c (p : Cantor×Cantor) := (p.2 (boundaryBlockStart n+i.val),f p.1)
    have hc : Continuous c := ((continuous_apply _).comp continuous_snd).prodMk (hf.comp continuous_fst)
    exact ⟨isClosed_eq ((continuous_apply _).comp continuous_snd) (hf.comp continuous_fst),
      (isOpen_discrete {b : Bool×Bool | b.1=b.2}).preimage hc⟩
  exact ⟨isClosed_iInter fun i=>(cl i).1,isOpen_iInter_of_finite fun i=>(cl i).2⟩

theorem boundaryReaderGraph_isGδ : IsGδ boundaryReaderGraph := by
  have e : boundaryReaderGraph =
      (⋂ n, {p : Cantor×Cantor | p.2∈boundarySentinel n (p.1 (boundaryBlockLabel n))}ᶜ) ∩
      (⋂ k, ⋃ n, if boundaryBlockLabel n=k then
        {p : Cantor×Cantor | p.2∈boundarySentinel n (!(p.1 k))} else ∅) := by
    ext p
    simp only [boundaryReaderGraph,mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_compl_iff,boundaryBody_mem,
      mem_iUnion,boundaryHit_mem]
    exact and_congr_right fun _=>forall_congr' fun k=>exists_congr fun n=>by
      by_cases h : boundaryBlockLabel n=k <;> simp [h]
  rw [e]
  refine (IsGδ.iInter fun n=>((boundarySentinel_joint_isClopen (continuous_apply _) n).compl.2).isGδ).inter
    (IsGδ.iInter fun k=>(isOpen_iUnion fun n=>?_).isGδ)
  split
  · exact (boundarySentinel_joint_isClopen
      ((continuous_of_discreteTopology (f:=Bool.not)).comp (continuous_apply k)) n).2
  · exact isOpen_empty

theorem printed_boundary_at_closed_null_ideal_Gdelta :
    ∃ G : Set (Cantor×Cantor),IsGδ G ∧
      (∀ a : Cantor,¬ InCompactNullSigmaIdeal {x | (a,x)∈G}) ∧
      ∀ A B : Set Cantor,(∃ a∈A,∃ b∈A,a≠b) → B.Nonempty → ¬ A×ˢB⊆G := by
  refine ⟨boundaryReaderGraph,boundaryReaderGraph_isGδ,boundaryReaderGraph_section_outside,?_⟩
  rintro A B ⟨a,ha,b,hb,hn⟩ ⟨x,hx⟩ hsub
  exact hn (boundaryReaderGraph_disjoint (hsub ⟨ha,hx⟩) (hsub ⟨hb,hx⟩))

#print axioms boundaryReaderGraph_isGδ
#print axioms printed_boundary_at_closed_null_ideal_Gdelta
end
end InvariantsUniversality.Chapter4.Eggleston
