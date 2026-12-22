module
public import WeightedSignedJoin16
public import WeightedAmbientPartition16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
variable {F G:PhysPlane→ℂ}{p:PhysPlane}{S:Set PhysPlane}
def SignedPL (B:PatchBank F S)(G:PhysPlane→ℂ)(χ:PhysPlane→ℝ):Prop:=
  Integrable (B.readL (ambientFlux χ G)) B.paramVolume ∧
    (∫x,B.readL (ambientFlux χ G) x ∂B.paramVolume)= -(2*Real.pi)*(fullTestedMass F G (fun q=>ENNReal.ofReal (χ q))).toReal ∧
    fullTestedMass F G (fun q=>ENNReal.ofReal (χ q))≠⊤
theorem PatchBank.off_zero_pl (B:PatchBank F S){O:Set PhysPlane}(off:∀q∈O,F q≠0){χ:PhysPlane→ℝ}(s:tsupport χ⊆O):SignedPL B G χ:=by
  have ae:B.readL (ambientFlux χ G)=ᵐ[B.paramVolume] 0:=by
    filter_upwards [B.volume_mem] with x xm
    have root: F (B.point x)=0:=((B.C x.1).reads x.2 xm.1).1
    have ns:B.point x∉tsupport χ:=fun h=>off _ (s h) root
    simp [PatchBank.readL,ambientFlux,fderiv_of_notMem_tsupport ℝ ns]
  have zero:fullTestedMass F G (fun q=>ENNReal.ofReal (χ q))=0:=by
    apply ENNReal.tsum_eq_zero.mpr;intro q
    by_cases n:q∈tsupport χ
    · simp [fullMass_off (off q (s n))]
    · simp [image_eq_zero_of_notMem_tsupport n]
  simp [SignedPL,zero,integrable_congr ae,integral_congr_ae ae]
theorem fullTested_sum {I:Type*}[Fintype I](G F:PhysPlane→ℂ)(f:I→PhysPlane→ℝ)(nn:∀i q,0≤f i q):
    fullTestedMass F G (fun q=>ENNReal.ofReal (∑i,f i q))=∑i,fullTestedMass F G (fun q=>ENNReal.ofReal (f i q)):=by
  unfold fullTestedMass
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>nn i _),Finset.sum_mul]
  exact Summable.tsum_finsetSum (fun _ _=>ENNReal.summable)
theorem signed_pl_locality (B:PatchBank F S){χ:PhysPlane→ℝ}(sc:ContDiff ℝ 2 χ)(nn:∀p,0≤χ p)(hc:HasCompactSupport χ)
    (loc:∀p∈tsupport χ,∃U:Set PhysPlane,U∈𝓝 p∧∀ψ:PhysPlane→ℝ,ContDiff ℝ 2 ψ→(∀q,0≤ψ q)→tsupport ψ⊆U→SignedPL B G ψ):
    SignedPL B G χ:=by
  choose U nb eq using fun x:tsupport χ=>loc x.val x.property
  obtain ⟨J,ρ,ok,one⟩:=physical_partition hc U nb
  let f(i:J)(q:PhysPlane):ℝ:=χ q*ρ i q
  have fc(i:J):ContDiff ℝ 2 (f i):=sc.mul (ok i).1
  have fn(i:J)(q):0≤f i q:=mul_nonneg (nn q) ((ok i).2.2.2 q)
  have sj(i:J):SignedPL B G (f i):=eq i.val (f i) (fc i) (fn i) (tsupport_mul_subset_right.trans (ok i).2.2.1)
  have total:(fun q=>∑i,f i q)=χ:=by
    ext q;change (∑i:J,χ q*ρ i q)=χ q
    rw [←Finset.mul_sum];by_cases inside:q∈tsupport χ
    · rw [(one q inside).eq_of_nhds,mul_one]
    · rw [image_eq_zero_of_notMem_tsupport inside,zero_mul]
  have fm:B.readL (ambientFlux χ G)=fun x=>∑i,B.readL (ambientFlux (f i) G) x:=by
    ext x;unfold PatchBank.readL ambientFlux
    rw [←congrArg (fun a:PhysPlane→ℝ=>fderiv ℝ a (B.point x)) total,fderiv_fun_sum (fun i _=>(fc i).differentiable (by decide) _)];simp
  have sums:fullTestedMass F G (fun q=>ENNReal.ofReal (χ q))=∑i,fullTestedMass F G (fun q=>ENNReal.ofReal (f i q)):=by
    exact (congrArg (fun b:PhysPlane→ℝ=>fullTestedMass F G (fun q=>ENNReal.ofReal (b q))) total).symm.trans (fullTested_sum G F f fn)
  have fin(i:J):fullTestedMass F G (fun q=>ENNReal.ofReal (f i q))≠⊤:=(sj i).2.2
  refine ⟨fm ▸ integrable_finsetSum _ (fun i _=>(sj i).1),?_,?_⟩
  · rw [fm,integral_finsetSum _ (fun i _=>(sj i).1),sums,ENNReal.toReal_sum (fun i _=>fin i),Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>(sj i).2.1)
  · rw [sums];exact (ENNReal.sum_lt_top.mpr fun i _=>(fin i).lt_top).ne
end EAC.ResultI.Weighted15.Divisor16
end
