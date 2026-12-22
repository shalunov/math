module
public import WeightedNormalizedTruncation16
public import WeightedIntrinsicOrder16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex MeromorphicOn MeromorphicAt
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
theorem bank_eq_intrinsic {g:ℂ→ℂ}{r:ℝ}{s:Set ℂ}{ω:ℂ→ℝ≥0∞}
    (an:AnalyticOnNhd ℂ g (closedBall 0 r))(ss: support ω⊆closedBall 0 r)(ins:closedBall (0:ℂ) r⊆s):
    (∑'t:s,ω t.val*((analyticOrderAt g t.val).toNat:ℝ≥0∞))=
      ∑t∈bank g 0 r,ω t*((orderAt g 0 r t).toNat:ℝ≥0∞):=by
  let w(t:ℂ):ℝ≥0∞:=ω t*((analyticOrderAt g t).toNat:ℝ≥0∞)
  have supp:support w⊆support ω:=by intro t nz zz;exact nz (by simp [w,zz])
  have same(t)(mem:t∈closedBall (0:ℂ) r):(orderAt g 0 r t).toNat=(analyticOrderAt g t).toNat:=by
    rw [orderAt,an.divisor_apply mem]
    cases he:analyticOrderAt g t using ENat.recTopCoe <;> simp
  have cards:support w⊆(bank g 0 r:Set ℂ):=by
    intro t nz;apply (Set.Finite.mem_toFinset _).mpr
    intro no
    have eq:orderAt g 0 r t=0:=no
    exact nz (by dsimp only [w];rw [←same t (ss (supp nz)),eq];simp)
  calc
    _=∑'t:ℂ,w t:=tsum_subtype_eq_of_support_subset (supp.trans (ss.trans ins))
    _=∑t∈bank g 0 r,w t:=tsum_eq_sum (fun q out=>notMem_support.mp (fun nz=>out (cards nz)))
    _=_:=by
      apply Finset.sum_congr rfl;intro t ht
      have m: t∈closedBall (0:ℂ) r:=(divisor g (closedBall 0 r)).supportWithinDomain ((Set.Finite.mem_toFinset _).mp ht)
      rw [same t m]
theorem bank_split_center {g:ℂ→ℂ}{r:ℝ}{s:Set ℂ}{ω:ℂ→ℝ≥0∞}(hr:0≤r)
    (an:AnalyticOnNhd ℂ g (closedBall 0 r))(ss: support ω⊆closedBall 0 r)(ins:closedBall (0:ℂ) r⊆s):
    ω 0*((analyticOrderAt g 0).toNat:ℝ≥0∞)+
      (∑'t:(s \ {0}:Set ℂ),ω t.val*((analyticOrderAt g t.val).toNat:ℝ≥0∞))=
      ∑t∈bank g 0 r,ω t*((orderAt g 0 r t).toNat:ℝ≥0∞):=by
  let w(t:ℂ):ℝ≥0∞:=ω t*((analyticOrderAt g t).toNat:ℝ≥0∞)
  let z:s:=⟨0,ins (mem_closedBall_self hr)⟩
  rw [←bank_eq_intrinsic an ss ins,ENNReal.tsum_eq_add_tsum_ite z]
  congr 1
  let u:(s \ {0}:Set ℂ)→s:=fun t=>⟨t.val,t.property.1⟩
  let f(t:s):ℝ≥0∞:=if t=z then 0 else w t.val
  have inj:Injective u:=fun a b eq=>Subtype.ext (congrArg (fun x:s=>x.val) eq)
  have sup:support f⊆range u:=by
    intro t nz;have ne:t≠z:=by rintro rfl;exact nz (if_pos rfl)
    exact ⟨⟨t.val,t.property,(fun e=>ne (Subtype.ext e))⟩,rfl⟩
  trans ∑'t:s,f t
  · rw [←inj.tsum_eq sup];apply tsum_congr;intro t;have ne:u t≠z:=fun e=>t.property.2 (congrArg Subtype.val e)
    simp [f,ne,u,w]
  · apply tsum_congr;intro t;by_cases h:t=z <;>simp [h,f,w]
end EAC.ResultI.Weighted15.Divisor16
end
