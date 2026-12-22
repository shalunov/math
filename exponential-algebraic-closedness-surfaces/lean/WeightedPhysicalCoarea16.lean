module
public import WeightedSliceCoarea16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
abbrev sliced (L:Plane→L[ℂ]ℂ)(E:Set Plane)(z:ℂ):ℝ≥0∞:=((E∩L ⁻¹' {z}).encard:ℝ≥0∞)
theorem singular_countable {F:Plane→ℂ}{U:Set Plane}(an:AnalyticOnNhd ℂ F U)(non:∀p∈U,F p=0→¬F=ᶠ[𝓝 p]0):
    ({q|q∈U ∧F q=0 ∧¬smoothGerm F q}:Set Plane).Countable:=by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  obtain ⟨A⟩:=full_point_normalization (an x hx.1) hx.2.1 (non x hx.1 hx.2.1)
  obtain ⟨W,prop,op,mem⟩:=_root_.mem_nhds_iff.mp (punctured_regular A)
  refine ⟨W,op,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨mem,hx⟩)⟩
  intro p pm;exact (prop pm.1 pm.2.2.1).resolve_right pm.2.2.2
theorem count_add {X:Type*}(p:ℕ→Set X)(dis:Pairwise (Disjoint on p)):
    (∑'i,(p i).encard.toENNReal)=(⋃i,p i).encard.toENNReal:=by
  have x:=ENNReal.tsum_biUnion (f:=fun _:X=>(1:ℝ≥0∞)) (pairwise_univ.mpr dis)
  simpa only [ENNReal.tsum_set_one] using x.symm
theorem physical_coarea {F:Plane→ℂ}{S T:Set Plane}(B:PatchBank F S)(L:Plane→L[ℂ]ℂ)(mt:MeasurableSet T):
    AEMeasurable (sliced L (S∩T)) volume ∧
    B.densityMeasure (fun _ v=>‖L v‖^2) T=∫⁻z,sliced L (S∩T) z:=by
  let A(i:ℕ):Set ℂ:=B.piece i∩(B.C i).φ ⁻¹' T
  let f(i:ℕ):ℂ→ℂ:=L∘(B.C i).φ
  have am(i):MeasurableSet (A i):=meas_part (B.pm i) ((B.C i).φa.continuousOn.mono inter_subset_left) mt
  have an(i):AnalyticOnNhd ℂ (f i) (B.C i).D:=fun z zm=>(L.analyticAt _).comp ((B.C i).φa z zm)
  have a(i):=coarea_plane (f i) (B.C i).od (am i) (fun _ zm=>zm.1.1) (fun z zm=>(((an i z zm).contDiffAt (n:=1)).restrict_scalars ℝ).contDiffWithinAt)
  let j(i:ℕ)(y:ℂ):ℝ≥0∞:=((A i∩(f i) ⁻¹' {y}).encard:ℝ≥0∞)
  have jm(i):AEMeasurable (j i) volume:=(a i).1
  have read(y:ℂ):(∑'i,j i y)=sliced L (S∩T) y:=by
    let P(i:ℕ):Set Plane:=(B.P i∩T)∩L ⁻¹' {y}
    have li(i):j i y=(P i).encard.toENNReal:=by
      let K:=A i∩(f i) ⁻¹' {y}
      have inj:InjOn (B.C i).φ K:=by
        intro x xm z zm eq
        exact ((B.C i).reads x xm.1.1.1).2.symm.trans ((congrArg (B.C i).τ eq).trans ((B.C i).reads z zm.1.1.1).2)
      have e:(B.C i).φ '' K=P i:=by
        ext x;constructor
        · rintro ⟨z,zm,rfl⟩;exact ⟨⟨zm.1.1.2,zm.1.2⟩,zm.2⟩
        · rintro ⟨⟨xm,tm⟩,ly⟩
          obtain ⟨z,zm,rfl⟩:=show x∈(B.C i).φ '' B.piece i from B.image_piece i ▸ xm
          exact ⟨z,⟨⟨zm,tm⟩,ly⟩,rfl⟩
      exact congrArg ENat.toENNReal (inj.encard_image.symm.trans (congrArg Set.encard e))
    have dis:Pairwise (Disjoint on P):=fun i i' ne=>(B.sep ne).mono (inter_subset_left.trans inter_subset_left) (inter_subset_left.trans inter_subset_left)
    have e:⋃i,P i=(S∩T)∩L ⁻¹' {y}:=by simp only [P,←iUnion_inter,B.total]
    simpa only [e] using (tsum_congr li).trans (count_add P dis)
  refine ⟨(AEMeasurable.ennreal_tsum jm).congr (.of_forall read),?_⟩
  rw [B.density_apply _ mt,PatchBank.action,←lintegral_congr_ae (.of_forall read),lintegral_tsum jm]
  apply tsum_congr;intro i;apply Eq.trans _ (a i).2
  apply setLIntegral_congr_fun (am i);intro z zm
  have der:deriv (f i) z=L (deriv (B.C i).φ z):=(L.hasFDerivAt.comp_hasDerivAt z (((B.C i).φa z zm.1.1).differentiableAt.hasDerivAt)).deriv
  change ENNReal.ofReal _=ENNReal.ofReal |(fderiv ℝ (f i) z).det|
  rw [normalized_jac ((an i z zm.1.1).differentiableAt),der]
end EAC.ResultI.Weighted15.Divisor16
end
