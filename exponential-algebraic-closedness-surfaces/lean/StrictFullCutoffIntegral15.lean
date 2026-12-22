module
public import StrictCrossingL1_15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Measure
namespace EAC.ResultI.StrictCone
variable {d : ℕ}

theorem dZ_continuous {f : Vec d → ℂ} (hf : ContDiff ℝ 1 f) (v : Vec d) :
    Continuous (fun x => dZ f x v) := by
  have c := hf.continuous_fderiv (by simp)
  exact ((c.clm_apply continuous_const).sub (continuous_const.mul
    (c.clm_apply continuous_const))).div_const _

theorem tsupport_dZ_subset (f : Vec d → ℂ) (v : Vec d) :
    tsupport (fun x => dZ f x v) ⊆ tsupport f := by
  intro x hx; by_contra h
  refine (not_not_intro hx) ?_
  apply notMem_tsupport_iff_eventuallyEq.mpr
  have q := (isClosed_tsupport f).isOpen_compl.mem_nhds h
  filter_upwards [q] with y hy
  simp [dZ,fderiv_of_notMem_tsupport ℝ (show y ∉ tsupport f from hy)]

theorem tsupport_wholeCut_in_torus (d : ℕ) {e : ℝ} (ep : 0 < e) :
    tsupport (@wholeCut d e) ⊆ {x : Vec d | Torus x} := by
  intro x hx j z
  refine (not_not_intro hx) ?_
  apply notMem_tsupport_iff_eventuallyEq.mpr
  have low : ‖x j‖ < e := by simpa [z] using ep
  filter_upwards [((continuous_apply j).norm.continuousAt.eventually_lt continuousAt_const low)] with y hy
  change (∏ i, cRad e (y i)) = 0
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  change ((radialCut e (y j) : ℝ) : ℂ) = 0
  rw [radialCut_low ep _ hy.le,Complex.ofReal_zero]

theorem remove_unitPoly {t : Vec (d+1)} (ht : t ∈ unitPoly (d+1)) (j : Fin (d+1)) :
    j.removeNth t ∈ unitPoly d := fun i _ => ht _ (Set.mem_univ _)

theorem test_cut_flux_limit (P : Matrix (Fin (d+1)) (Fin n) ℂ)
    (C : Rows n (d+1)) (u : Fin n → Vec (d+1) → ℂ)
    (an : ∀ i, AnalyticAt ℂ (u i) 0) (nz : ∀ i, u i 0 ≠ 0)
    (zero : ∀ᶠ z in 𝓝 (0:Vec (d+1)), ∀ j, z j=0 →
      (∀ k, k ≠ j → z k ≠ 0) → normedVolume P C u z = 0) :
    ∃ U ∈ 𝓝 (0:Vec (d+1)), ∀ ψ : Vec (d+1) → ℂ,
      Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ U → ∀ j,
      Tendsto (fun e : ℝ => ∫ t, (ψ t * dZ (wholeCut e) t (axis j)) *
        cofactorFlux P (chartMonomial C u) axis j t) (𝓝[>] 0) (𝓝 0) := by
  choose S hS K kp bound using actual_normal_annulus_error P C u an nz zero
  obtain ⟨V,hV,Vp,_,l1⟩ := crossing_L1_neighborhood P C u an nz zero
  let U := V ∩ ⋂ j, S j
  have hu : U ∈ 𝓝 0 := inter_mem hV (Filter.iInter_mem.mpr hS)
  refine ⟨U,hu,?_⟩
  intro ψ hc hs sub j
  obtain ⟨N,hn⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨A,ap,da⟩ := wholeCut_dZ_bound (d:=d)
  apply squeeze_zero_norm' (a:=fun e : ℝ => K j*(max 0 N*A)*(e*(1+|Real.log e|)))
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)), eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with e ep es
    let b (t : Vec (d+1)) := ψ t * dZ (wholeCut e) t (axis j)
    have supp : tsupport b ⊆ tsupport ψ := tsupport_mul_subset_left
    have it := (l1 b (hc.mul (dZ_continuous (wholeCut_c1 e) _)) (HasCompactSupport.mul_right hs)
      (fun x hx => (sub (supp hx)).1)).2 j
    rw [annulus_fubini j (cutoffRing e) it]
    · apply bound j e (max 0 N*A) ep (by linarith) (by positivity) b
      intro t ne
      have q := mul_ne_zero_iff.mp ne
      have hp : t ∈ tsupport ψ := subset_tsupport _ q.1
      refine ⟨Set.mem_iInter.mp (sub hp).2 j,(wholeCut_dZ_support ep q.2).2,?_⟩
      exact (norm_mul ..).le.trans ((mul_le_mul ((hn t hp).trans (le_max_right _ _)) (da e ep t j)
        (norm_nonneg _) (le_max_left _ _)).trans_eq (by ring))
    · intro t ne
      have q := mul_ne_zero_iff.mp ((mul_ne_zero_iff.mp ne).1)
      have hp : t ∈ tsupport ψ := subset_tsupport _ q.1
      exact ⟨(wholeCut_dZ_support ep q.2).1,remove_unitPoly (Vp (sub hp).1) j⟩
  · simpa using cutoff_error_rate.const_mul (K j*(max 0 N*A))

end EAC.ResultI.StrictCone
end
