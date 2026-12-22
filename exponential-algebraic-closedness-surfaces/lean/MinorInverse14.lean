module
public import MaximalMinor14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Minor14
open Geo SurfaceSigns Trace14
variable {p n N : ℕ}

theorem extend_smooth {f : Space p → Space n} {z : Space p} (h : ContDiffAt ℝ N f z) (i : Fin p ⊕ Fin n) :
    ContDiffAt ℝ N (extend f i) z := by
  cases i with
  | inl i => exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) i).contDiff.contDiffAt
  | inr i => exact contDiffAt_pi.mp h i

theorem inverse_minor {f : Space p → Space n} {z : Space p} {s : Index p n}
    (hN : 0<N) (hf : ContDiffAt ℝ N f z) (hm : Wins f z s) :
    ∃ g : Space p → Space p, ContDiffAt ℝ N g (minorMap f s z) ∧
      (∀ᶠ w in 𝓝 z, g (minorMap f s w) = w) ∧ (∀ᶠ v in 𝓝 (minorMap f s z), minorMap f s (g v) = v) ∧
      ∀ (j : Fin p ⊕ Fin n) (i : Fin p),
        |SurfaceSigns.part (extend f j ∘ g) (minorMap f s z) i| ≤ 1 := by
  let T := minorMap f s
  let A := matrixAt f z s
  have hn : (N:WithTop ℕ∞) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨hT,linear⟩ := lin_minor (s := s) hN hf
  have hinj : Function.Injective (fderiv ℝ T z) := by
    intro v w hw
    apply Matrix.mulVec_injective_iff_isUnit.mpr (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (abs_pos.mp (det_pos hm))))
    rw [← linear,← linear]
    exact hw
  obtain ⟨g,hg,gT,Tg⟩ := inverse_finite hN hT hinj
  refine ⟨g,hg,gT,Tg,?_⟩
  intro j i
  let H := extend f j ∘ g
  have ev : g (T z) = z := gT.self_of_nhds
  have hH : ContDiffAt ℝ N H (T z) := (show ContDiffAt ℝ N (extend f j) (g (T z)) by rw [ev];exact extend_smooth hf j).comp _ hg
  have dh := (hH.differentiableAt hn).hasFDerivAt.comp z ((hT.differentiableAt hn).hasFDerivAt)
  have evf : extend f j =ᶠ[𝓝 z] H ∘ T := gT.mono (fun w hw => (congrArg (extend f j) hw).symm)
  have eql := (dh.congr_of_eventuallyEq evf).fderiv
  let c (j : Fin p) := SurfaceSigns.part H (T z) j
  apply bounded_coeff hm j c _ i
  funext k
  rw [delta_eq_part ((extend_smooth hf j).differentiableAt hn)]
  change (fderiv ℝ (extend f j) z) (axis k) = (∑ a, c a • A a) k
  rw [eql,ContinuousLinearMap.comp_apply,linear,expand]
  simp only [axis,Matrix.mulVec_single_one,Matrix.col_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro t _
  exact mul_comm _ _

/-- Agreement of a ranked inverse with a smooth local inverse is only needed
relative to its actual domain; the global rank may have other discontinuities. -/
theorem selected_inverse {f : Space p → Space n} {s : Index p n} {S : Set (Space p)}
    {G : Space p → Space p} {v : Space p} (hv : v ∈ S) (hc : ContinuousWithinAt G S v)
    (he : ∀ w∈ S, minorMap f s (G w) = w) (hN : 0<N) (hf : ContDiffAt ℝ N f (G v))
    (hm : Wins f (G v) s) :
    ∃ g : Space p → Space p, ContDiffAt ℝ N g v ∧ G =ᶠ[𝓝[S] v] g ∧
      (∀ i : Fin p ⊕ Fin n, ContDiffAt ℝ N (extend f i ∘ g) v) ∧
      ∀ (j : Fin p ⊕ Fin n) (i : Fin p), |SurfaceSigns.part (extend f j ∘ g) v i| ≤ 1 := by
  obtain ⟨g,hg,gl,_,bound⟩ := inverse_minor hN hf hm
  rw [he v hv] at hg bound
  have eg := gl.self_of_nhds
  rw [he v hv] at eg
  refine ⟨g,hg,?_,fun i => (show ContDiffAt ℝ N (extend f i) (g v) by rw [eg];exact extend_smooth hf i).comp v hg,bound⟩
  filter_upwards [hc.tendsto.eventually gl,self_mem_nhdsWithin] with w hw he'
  rw [he w he'] at hw
  exact hw.symm
end EAC.ResultI.Count.HP.Uniform.Minor14
end
