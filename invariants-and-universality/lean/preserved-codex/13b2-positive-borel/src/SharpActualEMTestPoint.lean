import SharpActualEMTestTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v W Q D F T R I Z Y w : V.obj}
  {G : SharpEMDecoder V} {H : V.obj → Prop}
  {σ τ L M : V.obj}

/-- Necessity uses the indicated extra point v of this same word.
The low set Y includes every prescribed point below k. -/
theorem SharpEMBoundedTest.point (test : SharpEMBoundedTest G A γ k v I Z)
    (facts : SharpEMCandidateFacts V A γ (sharpEMWordWitness V γ σ τ L M))
    (pv : sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L M) v)
    (low : ∀ i, V.mem i Y ↔ sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L M) i ∧ V.mem i k) :
    (sharpEMReturns G A (sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L M)) ↔ V.sub Y I) ∧
    (sharpEMCheck V A (sharpEMWordWitness V γ σ τ L M) ↔ V.mem Y Z) := by
  obtain ⟨_,_,_,_,_,_,h,rk,read,steps⟩ := test.data
  have ret := test.bound.one_cap facts pv test.above h rk
  have all := test.bound.at_one facts pv test.above h rk
  have inside (r : sharpEMReturns G A (sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L M))) :
      V.sub Y I := by
    intro i iy
    obtain ⟨pi,ik⟩ := (low _).mp iy
    exact (read _).mpr ⟨ik,(facts.points _ pi).2.1,ret.mp r _ pi ik⟩
  refine ⟨⟨inside,?_⟩,⟨?_,test.sufficient facts low⟩⟩
  · intro yi
    exact ret.mpr (fun i pi ik => ((read _).mp (yi _ ((low _).mpr ⟨pi,ik⟩))).2.2)
  intro check
  obtain ⟨cl,st⟩ := all.mp check
  exact (steps _).mpr ⟨inside (ret.mpr cl),sharp_actual_em_step_subset (fun i => (low _).mp) st⟩

end IU13B2.Dyadic.InternalTree.Loom
