module
public import WeightedPhysicalOverlap16
public import WeightedOriginalBadCluster16
@[expose] public section
noncomputable section
open Filter Metric Set Topology MeasureTheory MeromorphicOn
open scoped Classical ENNReal
namespace EACJensen16
theorem from_counted_disc {T:ℕ}(f:ℂ→ℂ)(r:ℝ)(N:ℕ)(bank:Fin T→ℕ)(active:Fin T→Bool)
    (lower:(N:ℤ)≤∑ᶠs,divisor f (closedBall 0 r) s)
    (chart:let Z:=(divisor f (closedBall 0 r)).support;∃i:Z→Fin T,Function.Injective i ∧
      ∀u:Z,active (i u)=true ∧ divisor f (closedBall 0 r) u.val≤(bank (i u):ℤ)):
    N≤∑j,if active j then bank j else 0:=by
  classical
  let d:=divisor f (closedBall (0:ℂ) r)
  let Z:=d.support
  have finite:Z.Finite:=d.finiteSupport (isCompact_closedBall ..)
  let S:=finite.toFinset
  have full:(∑ᶠs,d s)=∑s∈S,d s:=by apply finsum_eq_sum_of_support_subset;intro s hs;exact finite.mem_toFinset.mpr hs
  change (N:ℤ)≤∑ᶠs,d s at lower;rw [full] at lower
  obtain ⟨i,inj,read⟩:=chart
  let key(u:↥S):=i ⟨u.val,finite.mem_toFinset.mp u.property⟩
  have ki:Function.Injective key:=by intro p q e;exact Subtype.ext (congrArg (fun u:Z=>u.val) (inj e))
  let v(j:Fin T):ℕ:=if active j then bank j else 0
  change N≤∑j,v j
  apply Int.ofNat_le.mp
  calc (N:ℤ)≤∑s∈S,d s:=lower
       _=∑s:↥S,d s.val:=(Finset.sum_coe_sort S d).symm
       _≤∑s:↥S,(v (key s):ℤ):=by
          apply Finset.sum_le_sum;intro s _;have e:=read ⟨s.val,finite.mem_toFinset.mp s.property⟩
          simpa only [v,key,e.1,ite_true] using e.2
       _≤∑s:Fin T,(v s:ℤ):=by
          apply Finset.sum_le_sum_of_injOn (s:=Finset.univ) (g:=fun i:Fin T=>(v i:ℤ)) key ki.injOn (Finset.subset_univ _) (fun _ _=>le_rfl)
          intros;positivity
       _=_:=by simp
end EACJensen16
end
