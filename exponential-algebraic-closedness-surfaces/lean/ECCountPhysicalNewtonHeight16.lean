module
public import ECCountOriginalFastDeficit16
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
@[expose] public section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter Topology Metric Real Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab StrictCone StrictCone.Freeze15
variable {n k:ℕ}{V:Set (Point n)}
def newtonMax (S:Finset (Row k))(ne:S.Nonempty)(y:Vec k):ℝ:=S.sup' ne (fun a=>(lin a y).re)
theorem newtonMax_cont (S:Finset (Row k))(ne:S.Nonempty):Continuous (newtonMax S ne):=by
  apply continuous_iff_continuousAt.2;intro x
  apply ContinuousAt.finset_sup'_apply;intro a _
  apply Complex.continuous_re.continuousAt.comp
  exact (lin_analytic a (fun i=>(analyticAt_pi_iff.mp (analyticAt_id (𝕜:=ℂ) (z:=x))) i)).continuousAt
def selectedSignal (w:WeightedContact V)(e:Fin k↪Fin n)(t:ℂ)(z:Vec 2):Vec k:=fun i=>w.s (t,z) (e i)
theorem principal_slot_height (w:WeightedContact V)(e:Fin k↪Fin n)(m:ℕ)(wt:∀i,scaleWeights w (e i)=m)
    (u:ℝ)(up:0<u)(x:Vec 2)(a:Row k):
    (lin a (addMap (selectRows e*w.U) (restored w u x))).re / (u⁻¹)^m=(lin a (selectedSignal w e u x)).re:=by
  have nz:(u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr up.ne'
  have rows(i:Fin k):addMap (selectRows e*w.U) (restored w u x) i= w.s (u,x) (e i)/(u:ℂ)^m:=by
    unfold restored;rw [←add_comp,Matrix.mul_assoc,w.right,Matrix.mul_one]
    change addMap (1:Rows n n) (fun j=>w.s (u,x) j/(u:ℂ)^scaleWeights w j) (e i)=_
    rw [add_one,wt]
  have eq:(u:ℂ)^m*lin a (addMap (selectRows e*w.U) (restored w u x))=lin a (selectedSignal w e u x):=by
    rw [lin,lin,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
    rw [rows];unfold selectedSignal;field_simp
  have h:=congrArg Complex.re eq
  rw [←Complex.ofReal_pow,Complex.re_ofReal_mul] at h
  simpa only [inv_pow,div_inv_eq_mul,mul_comm] using h
theorem selected_newton_uniform (w:WeightedContact V)(e:Fin k↪Fin n)(S:Finset (Row k))(ne:S.Nonempty)
    (K:Set (Vec 2))(ck:IsCompact K)(inc:K⊆w.O):
    TendstoUniformlyOn (fun t:ℝ=>fun z=>newtonMax S ne (selectedSignal w e t z))
      (fun z=>newtonMax S ne (selectedSignal w e 0 z)) (𝓝[>] 0) K:=by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact ck).mp
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  let F:ℝ×Vec 2→ℝ:=fun p=>newtonMax S ne (selectedSignal w e p.1 p.2)
  have cw:ContinuousAt F (0,x):=by
    apply (newtonMax_cont S ne).continuousAt.comp
    apply continuousAt_pi.mpr;intro i
    have s:ContinuousAt w.s ((0:ℂ),x):=(w.hol _ (inc hx)).continuousAt
    have q:ContinuousAt (fun p:ℝ×Vec 2=>((p.1:ℂ),p.2)) (0,x):=(Complex.continuous_ofReal.comp continuous_fst).continuousAt.prodMk continuous_snd.continuousAt
    exact (continuous_apply (e i)).continuousAt.comp ((s.comp_of_eq q (by simp)).congr (by rfl))
  have zc:Continuous (fun p:ℝ×Vec 2=>((0:ℝ),p.2)):=continuous_const.prodMk continuous_snd
  have zero:ContinuousAt (fun p:ℝ×Vec 2=>F (0,p.2)) (0,x):=cw.comp_of_eq zc.continuousAt rfl
  have result:=zero.tendsto.prodMk_nhds cw.tendsto
  change Tendsto (fun p:ℝ×Vec 2=>(F (0,p.2),F p)) _ _
  apply (result.mono_right (nhds_le_uniformity _)).mono_left
  rw [nhds_prod_eq];exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
end EAC.ResultI.Weighted15.Block16
end
