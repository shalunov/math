module
public import WeightedNormalizedDensity16
public import WeightedChartVolume16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
variable {F G:PhysPlane→ℂ}{p:PhysPlane}{S:Set PhysPlane}
theorem PatchBank.support_density (B:PatchBank F S){O:Set PhysPlane}(mo:MeasurableSet O)
    (L:SurfaceDensity)(outside:∀q∉O,∀v,L q v=0):B.densityMeasure L univ=B.densityMeasure L O:=by
  rw [B.density_apply L MeasurableSet.univ,B.density_apply L mo];unfold PatchBank.action
  simp only [preimage_univ,inter_univ]
  apply tsum_congr;intro i
  rw [←lintegral_indicator (B.pm i),
    ←lintegral_indicator (meas_part (B.pm i) ((B.C i).φa.continuousOn.mono inter_subset_left) mo)]
  apply lintegral_congr;intro z;by_cases pm:z∈B.piece i
  · rw [indicator_of_mem pm];by_cases ok:(B.C i).φ z∈O
    · rw [indicator_of_mem (show z∈B.piece i∩(B.C i).φ ⁻¹' O from ⟨pm,ok⟩)]
    · rw [indicator_of_notMem (show z∉B.piece i∩(B.C i).φ ⁻¹' O from fun h=>ok h.2)]
      simp [surfaceIntegrand,outside _ ok]
  · rw [indicator_of_notMem pm,indicator_of_notMem (show z∉B.piece i∩(B.C i).φ ⁻¹' O from fun h=>pm h.1)]
def allRegular (F:PhysPlane→ℂ)(S:Set PhysPlane)(p:PhysPlane):Prop:=∀ᶠq in 𝓝 p,F q=0→smoothGerm F q→q∈S
theorem local_volume_join (A:FullPointNormalization F p)(B:PatchBank F S)(all:allRegular F S p)
    (C:TestCollar A G):
    ∃O:Set PhysPlane,IsOpen O ∧p∈O ∧O⊆C.O ∧ ∀L:SurfaceDensity,AreaWeight L→(∀q∉O,∀v,L q v=0)→
      (∫⁻x,ENNReal.ofReal (B.readL L x) ∂B.paramVolume)=∑i,∫⁻z,surfaceIntegrand L (A.branch i) z:=by
  obtain ⟨P,op,pp,repr⟩:=normalized_density A B all
  let O:=P∩C.O
  have oo:IsOpen O:=op.inter C.op
  refine ⟨O,oo,⟨pp,C.mem⟩,inter_subset_right,?_⟩
  intro L wt out
  rw [B.total_action,B.support_density oo.measurableSet L out,repr oo.measurableSet inter_subset_left L wt]
  apply Finset.sum_congr rfl;intro i _
  apply setLIntegral_eq_of_support_subset
  intro z nz;have hit:A.branch i z∈O:=by
    by_contra no
    exact nz (by simp [surfaceIntegrand,out _ no])
  have sz:‖z‖<C.r i:=(C.lift i z hit.2).trans (half_lt_self (C.pos i))
  exact ⟨C.sub i (by simpa [mem_closedBall,dist_zero_right] using sz.le),hit⟩
theorem local_signed_join (A:FullPointNormalization F p)(B:PatchBank F S)(all:allRegular F S p)(C:TestCollar A G):
    ∃O:Set PhysPlane,IsOpen O∧p∈O∧O⊆C.O ∧∀L:SurfaceDensity,AreaWeight L→(∀q∉O,∀v,L q v=0)→
      AEStronglyMeasurable (B.readL L) B.paramVolume→
      (∀i,Integrable (fun z=>L (A.branch i z) (deriv (A.branch i) z)))→
      Integrable (B.readL L) B.paramVolume ∧(∫x,B.readL L x ∂B.paramVolume)=∑i,∫z,L (A.branch i z) (deriv (A.branch i) z):=by
  obtain ⟨O,oo,mem,inc,j⟩:=local_volume_join A B all C
  refine ⟨O,oo,mem,inc,?_⟩;intro L wt out meas ls
  have absL:=j _ (abs_weight wt) (by intro q no v;rw [out q no v,abs_zero])
  have absCost:Integrable (B.readL L) B.paramVolume:=by
    apply B.int_of_compact_support meas
    rw [←B.total_action,absL]
    apply ENNReal.sum_lt_top.mpr;intro i _
    simpa only [hasFiniteIntegral_iff_enorm,Real.enorm_eq_ofReal_abs,surfaceIntegrand] using (ls i).hasFiniteIntegral
  refine ⟨absCost,?_⟩
  have neg:AreaWeight (fun q v=>-L q v):=fun q v a=>by change -L q (a • v)=_;rw [wt];ring
  have hp:=j L wt out;have hn:=j _ neg (fun q no v=>by rw [out q no v,neg_zero])
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part absCost,hp]
  change _-(∫⁻x,ENNReal.ofReal (B.readL (fun q v=>-L q v) x) ∂B.paramVolume).toReal=_
  rw [hn,ENNReal.toReal_sum,ENNReal.toReal_sum,←Finset.sum_sub_distrib]
  · apply Finset.sum_congr rfl;intro i _
    exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part (ls i)).symm
  · intro i _;exact (ls i).neg.lintegral_lt_top.ne
  · intro i _;exact (ls i).lintegral_lt_top.ne
end EAC.ResultI.Weighted15.Divisor16
end
