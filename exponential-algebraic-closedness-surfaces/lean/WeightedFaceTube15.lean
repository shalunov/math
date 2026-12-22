module
public import WeightedPersistentFaces15
public import WeightedDetectSheet15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Fan
variable {n d:ℕ} {I:Type*} [Fintype I] [Nonempty I]

theorem strip_inside {U:Set (Vec d)} (near:U∈𝓝 0):
    ∃r:ℝ,0<r ∧ ∀ε:ℝ,0<ε→ε≤1→stripBox Finset.univ r r ε⊆U:=by
  obtain ⟨h,hp,hu⟩:=Metric.mem_nhds_iff.mp near
  refine ⟨h/4,by positivity,?_⟩
  intro ε ep e1 w hw;apply hu
  rw [mem_ball,dist_zero_right]
  have b:‖w‖≤h/4+(h/4)*ε:=by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i;have z:=hw i (mem_univ i)
    have bd:|(w i).re|≤h/4 ∧ |(w i).im|≤(h/4)*ε:=by
      simp [stripRect] at z;simpa [abs_le] using And.intro (And.intro z.1.1 z.2.1) (And.intro z.1.2 z.2.2)
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add bd.1 bd.2)
  nlinarith [mul_le_mul_of_nonneg_left e1 (show 0≤h/4 by positivity)]

theorem strip_mono_radius {a b:ℝ} (ab:a≤b) {ε:ℝ} (ep:0≤ε):
    stripBox (e:=d) Finset.univ a a ε⊆stripBox Finset.univ b b ε:=by
  intro x hx i hi;have h:=hx i hi
  simp [stripRect] at h ⊢
  exact ⟨⟨by linarith [h.1.1],by linarith [h.1.2,mul_le_mul_of_nonneg_right ab ep]⟩,⟨by linarith [h.2.1],by linarith [h.2.2,mul_le_mul_of_nonneg_right ab ep]⟩⟩

/-- Uniform O(ε) bound on all score gaps from a genuine real face box,
including additional tied scores. No a priori transversality of a fan is needed. -/
theorem face_strip_scores (A:I→Vec n→L[ℂ]ℂ) (i j:I) (u:Fin d→ℝ) (g:Vec d→Vec n)
    (ag:AnalyticAt ℂ g (realBase u)) (ties:∀ᶠ v in 𝓝 u,leadingFace A i j (g (realBase v))):
    ∃r:ℝ,0<r ∧ ∃C:ℝ,∀ε:ℝ,0<ε→ε≤1→∀w∈stripBox Finset.univ r r ε,
      (∀s,imaginary A s (g (realBase u+w)) ≤ imaginary A i (g (realBase u+w))+C*ε) ∧
      (∀s,imaginary A s (g (realBase u+w)) ≤ imaginary A j (g (realBase u+w))+C*ε):=by
  let v0:=realBase u
  let mark:=fun w:Vec d=>fun s:I=>imaginary A s (g (v0+w))
  have base:ContDiffAt ℝ 1 (fun w:Vec d=>g (v0+w)) 0:=by
    have a:ContDiffAt ℝ 1 g (v0+0):=by simpa [v0] using ((ag.contDiffAt (n:=1)).restrict_scalars ℝ)
    exact a.comp 0 (contDiffAt_const.add contDiffAt_id)
  have sm:ContDiffAt ℝ 1 mark 0:=contDiffAt_pi.mpr fun s=>(imaginary A s).contDiff.contDiffAt.comp _ base
  obtain ⟨L,U,nh,lip⟩:=sm.exists_lipschitzOnWith
  let π:=thin (e:=d) Finset.univ 0
  have cπ:Continuous π:=(continuous_thin _).comp (continuous_const.prodMk continuous_id)
  have zπ:π 0=0:=by funext i;exact Complex.ext (by simp [π,thin,thinCoord]) (by simp [π,thin,thinCoord])
  let vr:=fun w:Vec d=>fun k=>u k+(w k).re
  have vr0:vr 0=u:=by ext k;simp [vr]
  have vrc:Continuous vr:=by unfold vr;fun_prop
  have rv (w:Vec d):realBase (vr w)=v0+π w:=by
    funext i;apply Complex.ext <;>simp [realBase,vr,v0,π,thin,thinCoord]
  have t:∀ᶠw in 𝓝 (0:Vec d),leadingFace A i j (g (v0+π w)):=by
    have l:Tendsto vr (𝓝 0) (𝓝 u):=by simpa only [vr0] using (vrc.continuousAt (x:=0)).tendsto
    exact (l.eventually ties).mono (fun w h=>rv w ▸ h)
  have inn:∀ᶠw in 𝓝 (0:Vec d),w∈U ∧ π w∈U ∧ leadingFace A i j (g (v0+π w)):=by
    exact (show ∀ᶠw in 𝓝 (0:Vec d),w∈U from nh).and ((((show Tendsto π (𝓝 0) (𝓝 0) by simpa only [zπ] using (cπ.continuousAt (x:=0)).tendsto).eventually nh)).and t)
  obtain ⟨r,rp,cover⟩:=strip_inside inn
  refine ⟨r,rp,2*L*r,?_⟩
  intro ε ep e1 w hw
  obtain ⟨in₁,in₂,face⟩:=cover ε ep e1 hw
  have distm:=lip.dist_le_mul w in₁ (π w) in₂
  rw [dist_eq_norm,dist_eq_norm] at distm
  have bd (q:I):|mark w q-mark (π w) q|≤(L:ℝ)*(r*ε):=
    (norm_le_pi_norm (mark w-mark (π w)) q).trans (distm.trans (mul_le_mul_of_nonneg_left (strip_im_bound r rp.le ep.le hw).2 L.coe_nonneg))
  have lo (q:I):mark (π w) q≤mark (π w) i:=face.2 q
  have tie:mark (π w) i=mark (π w) j:=face.1
  constructor
  · intro q;change mark w q≤mark w i+_;nlinarith [(abs_le.mp (bd q)).2,(abs_le.mp (bd i)).1,lo q]
  · intro q;change mark w q≤mark w j+_;nlinarith [(abs_le.mp (bd q)).2,(abs_le.mp (bd j)).1,lo q]
end EAC.ResultI.Weighted15.Fan
end
