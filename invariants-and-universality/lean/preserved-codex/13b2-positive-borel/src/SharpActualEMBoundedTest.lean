import SharpActualEMReturnStock
import SharpActualEMStepStock
import SharpActualEMOffCandidate
import SharpActualEMRanksAgree
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v W Q D F T R I Z Y w : V.obj}
  {G : SharpEMDecoder V} {H : V.obj → Prop}
  {σ τ L M : V.obj}

/-- The two stocks I and Z and the cap v are all chosen before the
diagrams. No word hypothesis enters the construction of either set. -/
structure SharpEMBoundedTest (G : SharpEMDecoder V) (A γ k v I Z : V.obj) : Prop where
  bound : SharpEMSearchBound V A γ k
  above : V.mem k v
  data : ∃ W Q D F T R, sharpEMCutFrame V A v W Q D F T ∧ SharpEMLocalRanks G A v W Q T R ∧
    sharpEMReturnStock V γ k R I ∧ sharpEMStepStock G A W Q T I Z

theorem sharp_actual_em_bounded_test (G : SharpEMDecoder V)
    (og : V.Ordinal γ) (ag : V.sub A γ) (bound : SharpEMSearchBound V A γ k)
    (ov : V.Ordinal v) (kv : V.mem k v) :
    ∃ I Z, SharpEMBoundedTest G A γ k v I Z := by
  obtain ⟨W,Q,D,F,T,h⟩ := sharp_actual_em_cut_at A ov
  obtain ⟨R,rk⟩ := sharp_actual_em_local_ranks G h
  obtain ⟨I,read⟩ := sharp_actual_em_return_stock (γ := γ) bound.ord ov kv rk.graph
  obtain ⟨Z,steps⟩ := sharp_actual_em_step_stock G og ag h
    (I := I) (fun i ii => ⟨ord_mem bound.ord ((read _).mp ii).1,((read _).mp ii).2.1⟩)
  exact ⟨I,Z,bound,kv,W,Q,D,F,T,R,h,rk,read,steps⟩

/-- Sufficiency uses no tail membership or freely chosen word points.
Even the height of the testing frame can be prescribed above k. -/
theorem SharpEMBoundedTest.sufficient (test : SharpEMBoundedTest G A γ k v I Z)
    (facts : SharpEMCandidateFacts V A γ (sharpEMWordWitness V γ σ τ L M))
    (low : ∀ i, V.mem i Y ↔ sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L M) i ∧ V.mem i k)
    (pass : V.mem Y Z) : sharpEMCheck V A (sharpEMWordWitness V γ σ τ L M) := by
  obtain ⟨_,_,_,_,_,_,h,rk,read,steps⟩ := test.data
  obtain ⟨yi,stay⟩ := (steps _).mp pass
  apply test.bound.sufficient facts test.above h rk
  · exact fun i pi ik => ((read _).mp (yi _ ((low _).mpr ⟨pi,ik⟩))).2.2
  exact sharp_actual_em_step_subset (fun i => (low i).mpr) stay

theorem SharpEMBoundedTest.down (test : SharpEMBoundedTest G A γ k v I Z) {X : V.obj}
    (pass : V.mem Y Z) (sub : V.sub X Y) : V.mem X Z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,steps⟩ := test.data
  exact steps.down pass sub

end IU13B2.Dyadic.InternalTree.Loom
