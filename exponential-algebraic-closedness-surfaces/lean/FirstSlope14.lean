module
public import ThomSheets14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Slope14
open Geo SurfaceSigns SurfaceCount Exact14
variable {I : Type} {p r B n K : ℕ}

/-- A genuine bounded first-order atlas coefficient at every point of
the open cube, with the chain rule along *every* segment. No mixed jet asserted. -/
def SlopeBound (B : ℕ) (f : Space p → ℝ) : Prop :=
  (∀ u, cube u → |f u| ≤ 1) ∧ ∃ A : Space p → Space p,
    (∀ u, cube u → ∀ i, |A u i| ≤ B) ∧
    ∀ u v, cube u → cube v → ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun a => f (mix u v a)) (∑ i, (v i-u i)*A (mix u v t) i) t

theorem of_jet {f : Space p → ℝ} (hr : 0 < r) (h : JetBound r B f) : SlopeBound B f := by
  obtain ⟨hc,D,hD,h0,hB⟩ := h
  refine ⟨hc,fun u i => D (bump 0 i) u,fun u hu i => hB _ (fun j => ?_) u hu,?_⟩
  · simp [bump];split <;> omega
  intro u v hu hv t ht
  simpa only [h0] using hD 0 (fun _ => hr) u v hu hv t ht

theorem mono {f : Space p → ℝ} {C : ℕ} (h : SlopeBound B f) (hle : B ≤ C) : SlopeBound C f := by
  obtain ⟨hf,A,hA,ht⟩ := h
  exact ⟨hf,A,fun u hu i => (hA u hu i).trans (by exact_mod_cast hle),ht⟩

theorem slope_zero : SlopeBound B (fun _ : Space p => 0) := by
  refine ⟨by simp,fun _ _ => 0,by simp,?_⟩
  intro u v hu hv t ht
  simpa using hasDerivAt_const t (0:ℝ)

theorem linear_expand (L : Space n →L[ℝ] ℝ) (v : Space n) :
    L v = ∑ i, v i * L (SurfaceSigns.axis i) := by
  have e : (∑ i, v i • SurfaceSigns.axis i) = v := by
    funext j
    simp [Finset.sum_apply,SurfaceSigns.axis,Pi.single_apply]
  calc
    L v = L (∑ i, v i • SurfaceSigns.axis i) := congrArg L e.symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]

theorem lift_slope {G : Space p → Space n} {g : Space n → ℝ} {D : Set (Space n)}
    (hG : ∀ i, SlopeBound B (fun u => G u i))
    (hD : ∀ u, cube u → G u ∈ D) (hbound : ∀ v ∈ D, |g v| ≤ 1)
    (hlocal : ∀ v ∈ D, ∃ h : Space n → ℝ, AnalyticAt ℝ h v ∧
      g =ᶠ[𝓝[D] v] h ∧ ∀ i, |SurfaceSigns.part h v i| ≤ 1) :
    SlopeBound (n*B) (fun u => g (G u)) := by
  classical
  choose A hA hline using fun i => (hG i).2
  let branch (v : Space n) := if hv : v ∈ D then (hlocal v hv).choose else fun _ => (0:ℝ)
  have HB (v) (hv : v ∈ D) : AnalyticAt ℝ (branch v) v ∧
       g =ᶠ[𝓝[D] v] branch v ∧ ∀ i, |SurfaceSigns.part (branch v) v i| ≤ 1 := by
    simpa only [branch,dite_eq_left hv] using (hlocal v hv).choose_spec
  let C (u : Space p) (i : Fin p) := ∑ k, A k u i * SurfaceSigns.part (branch (G u)) (G u) k
  refine ⟨fun u hu => hbound _ (hD u hu),C,?_,?_⟩
  · intro u hu i
    change |∑ k, A k u i * SurfaceSigns.part (branch (G u)) (G u) k| ≤ ((n*B : ℕ):ℝ)
    rw [Nat.cast_mul]
    refine (sum_abs (B := (B:ℝ)) _ (fun k => ?_)).trans_eq (by rw [Fintype.card_fin])
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left ((HB _ (hD u hu)).2.2 k) (abs_nonneg _)).trans
      (by simpa using hA k u hu i)
  intro u v hu hv t ht
  let w := mix u v t
  let z := G w
  have hw : cube w := segment hu hv ht
  have hz : z ∈ D := hD w hw
  let T : Space n := fun k => ∑ i, (v i-u i)*A k w i
  have hd : HasDerivAt (fun a => G (mix u v a)) T t :=
    hasDerivAt_pi.mpr (fun k => hline k u v hu hv t ht)
  have htC : ∀ᶠ a in 𝓝 t, cube (mix u v a) := by
    apply eventually_all.mpr
    intro i
    have h : ContinuousAt (fun a : ℝ => mix u v a i) t := by unfold mix;fun_prop
    exact h (Ioo_mem_nhds (hw i).1 (hw i).2)
  have hInto : Tendsto (fun a => G (mix u v a)) (𝓝 t) (𝓝[D] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨hd.continuousAt,htC.mono fun a ha => hD _ ha⟩
  have hL := HB z hz
  have H := hL.1.differentiableAt.hasFDerivAt.comp_hasDerivAt t hd
  have eqG := hL.2.1.comp_tendsto hInto
  have hfinal := H.congr_of_eventuallyEq eqG
  convert hfinal using 1
  · rfl
  change ∑ i, (v i-u i) * ∑ k, A k w i * SurfaceSigns.part (branch z) z k = fderiv ℝ (branch z) z T
  rw [linear_expand]
  simp only [T,Finset.sum_mul,Finset.mul_sum,SurfaceSigns.part,mul_assoc]
  rw [Finset.sum_comm]
end EAC.ResultI.Count.HP.Uniform.Slope14
end
