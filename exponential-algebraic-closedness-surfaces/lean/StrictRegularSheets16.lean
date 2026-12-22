module
public import StrictGlobalMarks16
public import StrictProductMeasure15
public import Mathlib.MeasureTheory.Function.Jacobian
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Measure
open scoped Classical
namespace EAC.ResultI.Toric16.FiniteAtlas
open StrictCone
variable {n d:ℕ} {J:Type} [Fintype J] {W V:Set (Point n)} {R:Point n→Prop} {f:J→Vec n→ℂ}

def SignedChart.orig (c:SignedChart W f d):Vec d→Vec n:=flip c.mask ∘ c.g
def SignedChart.base (c:SignedChart W f d) (π:Vec n→Vec d):Vec d→Vec d:=π∘c.orig

theorem SignedChart.orig_an (c:SignedChart W f d) (t:Vec d) (ht:t∈ball 0 (2*c.rad)) (tg:Torus (c.g t)):
    AnalyticAt ℂ c.orig t:=by
  apply analyticAt_pi_iff.mpr;intro i
  have a:=analyticAt_pi_iff.mp (c.analytic _ ht) i
  cases e:c.mask i with
  | false=>simpa [SignedChart.orig,Function.comp_def,flip,e] using a
  | true=>simpa [SignedChart.orig,Function.comp_def,flip,e] using a.fun_inv (tg i)

theorem SignedChart.clean (c:SignedChart W f d) (π:Vec n→Vec d) (ap:∀x,AnalyticAt ℂ π x):
    ∀ᵐ y:Vec d,∀t∈closedBall 0 c.rad,Torus (c.g t)→c.base π t=y→Torus t ∧ (fderiv ℂ (c.base π) t).det≠0:=by
  let S:={t∈closedBall (0:Vec d) c.rad|Torus (c.g t)}
  let F:=c.base π
  let A:={t∈S|¬Torus t}
  let B:={t∈S|(fderiv ℂ F t).det=0}
  have diff(t)(ht:t∈S):DifferentiableAt ℂ F t:=
    ((ap _).comp (c.orig_an t (closedBall_subset_ball (by linarith [c.positive]) ht.1) ht.2)).differentiableAt
  have na:volume (F '' A)=0:=addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (fun z hz=>((diff z hz.1).restrictScalars ℝ).differentiableWithinAt) (measure_mono_null (fun _ hx=>hx.2) (ae_iff.mp (ae_torus d)))
  have nb:volume (F '' B)=0:=by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f':=fun t=>(fderiv ℂ F t).restrictScalars ℝ)
      (fun t h=>((diff t h.1).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
    intro t ht;apply abs_eq_zero.mp;rw [normSq_real_det,ht.2,norm_zero];norm_num
  have ea:∀ᵐ y:Vec d,y∉F '' A:=compl_mem_ae_iff.mpr na
  have eb:∀ᵐ y:Vec d,y∉F '' B:=compl_mem_ae_iff.mpr nb
  filter_upwards [ea,eb] with y a b t ht tg eq
  exact ⟨by_contra fun nt=>a ⟨t,⟨⟨ht,tg⟩,nt⟩,eq⟩,fun nd=>b ⟨t,⟨⟨ht,tg⟩,nd⟩,eq⟩⟩

/-- For almost every value of ANY common polynomial/holomorphic base, EACH
point of W over that value has a regular, source-torus lift in the marked
atlas. No constant covering degree or global smooth model is assumed. -/
theorem regular_lifts (fib:FiberModel V R W) (π:Vec n→Vec (n-2)) (ap:∀x,AnalyticAt ℂ π x)
    (B:Finset (SignedChart W f (n-2)))
    (cov:compactify (Prod.snd '' W)⊆⋃c∈B,c.draw '' closedBall 0 c.rad):
    ∀ᵐ y:Vec (n-2),∀w∈W,π w.2=y→∃c∈B,∃t∈closedBall 0 c.rad,
        Torus t ∧ c.orig t=w.2 ∧ (fderiv ℂ (c.base π) t).det≠0:=by
  have each(c:{c//c∈B}):∀ᵐ y:Vec (n-2),∀t∈closedBall 0 c.1.rad,Torus (c.1.g t)→c.1.base π t=y→
      Torus t ∧ (fderiv ℂ (c.1.base π) t).det≠0:=c.1.clean π ap
  filter_upwards [ae_all_iff.mpr each] with y clean w hw wy
  have tr:=fib.closed.1 _ hw
  obtain ⟨c,hc,t,ht,hit⟩:=mem_iUnion₂.mp (cov (subset_closure ⟨_,⟨w,hw,rfl⟩,rfl⟩))
  have raw:c.g t=flip c.mask w.2:=(cube_open c.mask).injective (hit.trans (cube_torus _ tr).symm)
  have eq:c.orig t=w.2:=by change flip c.mask (c.g t)=_;rw [raw,flip_twice]
  obtain ⟨t0,det⟩:=clean ⟨c,hc⟩ t ht (raw ▸ flip_torus _ tr) ((congrArg π eq).trans wy)
  exact ⟨c,hc,t,ht,t0,eq,det⟩
end EAC.ResultI.Toric16.FiniteAtlas
end
