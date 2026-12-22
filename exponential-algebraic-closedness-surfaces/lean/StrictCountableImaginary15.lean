module
public import StrictPhaseStabilizer15
public import StrictGenericRankPoint15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open StrictCone StrictCone.Freeze15
variable {d:ℕ} {J:Type}
theorem imaginary_mem {v b:Fin d→ℝ} {r:ℝ} (pos:0<r) (h:b∈ball v r):
    imagCenter b ∈ ball (imagCenter v) r := by
  apply (dist_pi_lt_iff pos).mpr;intro i
  simp only [imagCenter,imagScalar_dist];exact (dist_pi_lt_iff pos).mp h i

/-- A countable collection of analytic germs on a COMMON complex neighborhood admits
one arbitrarily close imaginary center where every nontrivial germ is nonzero.
Analyticity merely on possibly shrinking unrelated balls would not suffice. -/
theorem countable_imaginary_near [Countable J] (v:Fin d→ℝ) (f:J→Vec d→ℂ)
    {r:ℝ} (rp:0<r) (an:∀j,AnalyticOnNhd ℂ (f j) (ball (imagCenter v) r))
    (nz:∀j,¬(f j=ᶠ[𝓝 (imagCenter v)] fun _=>0)):
    ∀ᶠ b₀ in 𝓝 v,∃ᶠ b in 𝓝 b₀,∀j,f j (imagCenter b)≠0:=by
  let B:=ball v r
  have op:IsOpen B:=isOpen_ball
  let _ :BaireSpace B:=op.baireSpace
  let U (j:J):Set B:={b | f j (imagCenter b.val)≠0}
  have ic:Continuous (imagCenter (d:=d)):=continuous_pi fun i=>by unfold imagCenter imagScalar;fun_prop
  have uo (j:J):IsOpen (U j):=by
    apply isOpen_ne_fun _ continuous_const
    exact continuousOn_iff_continuous_domRestrict.mp ((an j).continuousOn.comp ic.continuousOn (fun _ h=>imaginary_mem rp h))
  have ud (j:J):Dense (U j):=by
    apply dense_iff_inter_open.mpr
    intro T ht ht'
    obtain ⟨b,hb⟩:=ht'
    by_contra! empty
    have atb:=imaginary_mem rp b.property
    have vanish:∀ᶠ y in 𝓝 b.val,f j (imagCenter y)=0:=by
      filter_upwards [(op.isOpenMap_subtype_val _ ht).mem_nhds ⟨b,hb,rfl⟩] with y hy
      obtain ⟨z,hz,rfl⟩:=hy
      by_contra hn
      exact (Set.notMem_empty z) (empty ▸ (show z∈T ∩ U j from ⟨hz,hn⟩))
    have germ:=imaginary_germ b.val (an j _ atb) vanish
    apply nz j
    filter_upwards [ball_mem_nhds (imagCenter v) rp] with z hz
    exact (an j).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected atb germ hz
  have de:Dense {z:B|∀j,f j (imagCenter z.val)≠0}:=(dense_iInter_of_isOpen uo ud).mono (fun z hz j=>mem_iInter.mp hz j)
  filter_upwards [ball_mem_nhds v rp] with w hw
  let v0:B:=⟨w,hw⟩
  have fr:=mem_closure_iff_frequently.mp (de v0)
  rw [←op.nhdsWithin_eq v0.property]
  exact (frequently_nhds_subtype_iff B v0 _).mp fr
theorem countable_imaginary [Countable J] (v:Fin d→ℝ) (f:J→Vec d→ℂ)
    {r:ℝ} (rp:0<r) (an:∀j,AnalyticOnNhd ℂ (f j) (ball (imagCenter v) r))
    (nz:∀j,¬(f j=ᶠ[𝓝 (imagCenter v)] fun _=>0)):
    ∃ᶠ b in 𝓝 v,∀j,f j (imagCenter b)≠0:=(countable_imaginary_near v f rp an nz).self_of_nhds
end EAC.ResultI.Phase15
end
