module
public import StrictFullDivisorMass16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory 
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
theorem weighted_full_exhaust (F G:PhysPlane→ℂ)(X:Set PhysPlane)(N:ℕ)(total:ℝ≥0∞)
    (bounded:∀{m:ℕ}(x:Fin m→PhysPlane),Function.Injective x→(∀i,x i∈X)→
      (∀i,0<fullMass F G (x i))→(N:ℝ≥0∞)*(∑i,(fullMass F G (x i):ℝ≥0∞))≤total):
    (N:ℝ≥0∞)*fullRegionMass F G X≤total:=by
  classical
  rw [fullRegionMass,ENNReal.tsum_eq_iSup_sum,ENNReal.mul_iSup];apply iSup_le;intro I
  let T:=I.filter fun i=>0<fullMass F G i.val
  have sel(i:↥T):0<fullMass F G i.val.val:=(Finset.mem_filter.mp i.property).2
  let e:Fin T.card≃↥T:=(Fintype.equivFinOfCardEq (by simp)).symm
  let x:=fun i:Fin T.card=>(e i).val.val
  have inj:Function.Injective x:=Subtype.val_injective.comp (Subtype.val_injective.comp e.injective)
  have cap:=bounded x inj (fun i=>(e i).val.property) (fun i=>sel (e i))
  change (N:ℝ≥0∞)*∑i:Fin T.card,(fullMass F G (e i).val.val:ℝ≥0∞)≤total at cap
  rw [e.sum_comp (fun i:↥T=>(fullMass F G i.val.val:ℝ≥0∞)),Finset.sum_coe_sort T (fun i:↥X=>(fullMass F G i.val:ℝ≥0∞))] at cap
  have eq:∑i∈I,(fullMass F G i.val:ℝ≥0∞)=∑i∈T,(fullMass F G i.val:ℝ≥0∞):=by
    symm;apply Finset.sum_subset (Finset.filter_subset ..)
    intro a ai na;have h:¬0<fullMass F G a.val:=fun h=>na (Finset.mem_filter.mpr ⟨ai,h⟩)
    simp [Nat.eq_zero_of_not_pos h]
  rwa [eq]
end EAC.ResultI.Weighted15.Divisor16
end
