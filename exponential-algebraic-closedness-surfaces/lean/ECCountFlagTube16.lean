module
public import ECCountCriticalAngles16
public import ECCountGrassmann16
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Matrix Module
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Normal14
variable {p d k:ℕ}
theorem flag_projections (S T:Submodule ℝ (Space d))(sub:S≤T):
    ∃ k l:ℕ,finrank ℝ T+k=d ∧ finrank ℝ S+l=finrank ℝ T ∧
      ∃A:Space d→ₗ[ℝ]Space k,∃B:Space d→ₗ[ℝ]Space l,
        Function.Surjective (A.prod B) ∧ T≤A.ker ∧ S≤B.ker:=by
  classical
  obtain ⟨U,tu⟩:=T.exists_isCompl
  let S':Submodule ℝ T:=S.comap T.subtype
  obtain ⟨V,sv⟩:=S'.exists_isCompl
  let e:=Submodule.prodEquivOfIsCompl T U tu
  let h:=Submodule.prodEquivOfIsCompl S' V sv
  let a:U≃ₗ[ℝ]Space (finrank ℝ U):=(Module.finBasis ℝ U).equivFun
  let _ : Module.Free ℝ V := Module.Free.of_divisionRing ℝ V
  let _ : FiniteDimensional ℝ V := FiniteDimensional.of_injective V.subtype V.injective_subtype
  let b:V≃ₗ[ℝ]Space (finrank ℝ V):=(Module.finBasis ℝ V).equivFun
  let A:=a.toLinearMap.comp ((LinearMap.snd ℝ T U).comp e.symm.toLinearMap)
  let B:=b.toLinearMap.comp ((LinearMap.snd ℝ S' V).comp (h.symm.toLinearMap.comp ((LinearMap.fst ℝ T U).comp e.symm.toLinearMap)))
  refine ⟨_,_,by simpa only [Module.finrank_pi,Fintype.card_fin] using Submodule.finrank_add_eq_of_isCompl tu,?_,A,B,?_,?_,?_⟩
  · have ds:finrank ℝ S'=finrank ℝ S:=(Submodule.comapSubtypeEquivOfLe sub).finrank_eq
    rw [←ds];exact Submodule.finrank_add_eq_of_isCompl sv
  · rintro ⟨x,y⟩;refine ⟨e (h (0,b.symm y),a.symm x),?_⟩
    change (a ((e.symm (e _)).2),b ((h.symm ((e.symm (e _)).1)).2))=(x,y)
    simp only [LinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply]
  · intro v hv;change a (e.symm v).2=0
    rw [(Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero T U tu).mpr hv,map_zero]
  · intro v hv;let w:T:=⟨v,sub hv⟩
    change b (h.symm (e.symm (w:Space d)).1).2=0
    rw [show e.symm (w:Space d)=(w,0) from Submodule.prodEquivOfIsCompl_symm_apply_left T U tu w,
        show (h.symm w).2=0 from (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero S' V sv).mpr hv,map_zero]

def extendReal (A:Space d→ₗ[ℝ]Space k):Vec d→L[ℂ]Vec k:=
  ((LinearMap.toMatrix' A).map (algebraMap ℝ ℂ)).mulVecLin.toContinuousLinearMap

theorem extend_read (A:Space d→ₗ[ℝ]Space k)(z:Vec d):
    realVector (extendReal A z)=A (realVector z) ∧ imagVec (extendReal A z)=A (imagVec z):=by
  constructor <;> funext j
  · rw [←LinearMap.toMatrix'_mulVec A (realVector z)]
    simp [extendReal,Matrix.mulVec,dotProduct,realVector,Complex.re_sum,Complex.mul_re]
  · rw [←LinearMap.toMatrix'_mulVec A (imagVec z)]
    simp [extendReal,Matrix.mulVec,dotProduct,imagVec,Complex.im_sum,Complex.mul_im]

/-- Exact escape upper bound for one face: the modulus error lives in T,
the argument error only in its smaller linear subspace S. No count of
possible errors, choice of a complement, or generic modulus is assumed. -/
theorem unequal_drift_null (f:Vec p→Vec d)(S T:Submodule ℝ (Space d))(sub:S≤T)
    (room:p+finrank ℝ T≤d)(loss:p+finrank ℝ S<d)(r:Space d):
    volume {b:Space d|∃z,AnalyticAt ℂ f z ∧r-realVector (f z)∈T ∧ b-imagVec (f z)∈S}=0:=by
  obtain ⟨k,l,kt,ls,A,B,onto,at',bs⟩:=flag_projections S T sub
  let F:Vec p→Vec k:=extendReal A∘f
  let G:Vec p→Vec l:=extendReal B∘f
  let V:=prescribedImage F G (A r)
  have null:volume V=0:=holomorphic_tube_null p k l (by omega) (by omega) F G (A r)
  have ae:∀ᵐ w:Space k × Space l,w∈Vᶜ:=compl_mem_ae_iff.mpr null
  let _ : (volume:Measure (Space k × Space l)).IsAddHaarMeasure:=by change (volume.prod volume).IsAddHaarMeasure;infer_instance
  have avoid:∀ᵐ b:Space d,(A.prod B) b∈Vᶜ:=(ae_comp_linearMap_mem_iff (A.prod B) volume volume onto (prescribed_measurable ..).compl).mpr ae
  apply compl_mem_ae_iff.mp;filter_upwards [avoid] with b good
  rintro ⟨z,af,real,im⟩
  have one: A r=A (realVector (f z)):=sub_eq_zero.mp (by rw [←map_sub];exact at' real)
  have two: A b=A (imagVec (f z)):=sub_eq_zero.mp (by rw [←map_sub];exact at' (sub im))
  have three: B b=B (imagVec (f z)):=sub_eq_zero.mp (by rw [←map_sub];exact bs im)
  exact good ⟨z,((extendReal A).analyticAt _).comp af,((extendReal B).analyticAt _).comp af,
    (extend_read A _).1.trans one.symm,Prod.ext ((extend_read A _).2.trans two.symm) ((extend_read B _).2.trans three.symm)⟩
end EAC.ResultI.Phase15
end


