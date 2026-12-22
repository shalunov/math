module
public import StrictDivisorBound15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Matrix Module
namespace EAC.ResultI.StrictCone
variable {d n : ℕ}

theorem cornerJac_diff_coord (C : Rows n d) (u : Fin n → Vec d → ℂ) (t : Vec d)
    (ha : ∀ i, AnalyticAt ℂ (u i) t) (nz : ∀ i, u i t ≠ 0) (i j) :
    DifferentiableAt ℂ (fun y => cornerJac C u y i j) t := by
  unfold cornerJac
  apply DifferentiableAt.add (𝕜:=ℂ) (g:=fun y : Vec d => fderiv ℂ (u i) y (y * Pi.single j 1) / u i y) (differentiableAt_const _)
  simp only [div_eq_mul_inv]
  apply DifferentiableAt.mul _ ((ha i).differentiableAt.inv (nz i))
  apply (ha i).fderiv.differentiableAt.clm_apply
  exact differentiableAt_id.mul (differentiableAt_const _)

def normedVolume (P : Matrix (Fin d) (Fin n) ℂ) (C : Rows n d)
    (u : Fin n → Vec d → ℂ) (y : Vec d) := (P * cornerJac C u y).det

theorem normedVolume_diff (P : Matrix (Fin d) (Fin n) ℂ) (C : Rows n d)
    (u : Fin n → Vec d → ℂ) (t : Vec d) (ha : ∀ i, AnalyticAt ℂ (u i) t) (nz : ∀ i, u i t ≠ 0) :
    DifferentiableAt ℂ (normedVolume P C u) t := by
  have coord := cornerJac_diff_coord C u t ha nz
  change DifferentiableAt ℂ (fun z => (P * cornerJac C u z).det) t
  simp only [Matrix.det_apply',Matrix.mul_apply]
  fun_prop (disch := first | assumption | apply coord)

theorem dense_face_zero {r : ℝ} (rp : 0 < r) (f : Vec d → ℂ) (c : ContinuousOn f (polyDisc r)) (j : Fin d)
    (van : ∀ z ∈ polyDisc r, z j = 0 → (∀ k, k≠j → z k ≠ 0) → f z=0) :
    ∀ z ∈ polyDisc r, z j=0 → f z=0 := by
  intro x hx zero
  let g (s : ℂ) (k : Fin d) : ℂ := if k=j then 0 else if x k=0 then s else x k
  have gt : Tendsto g (𝓝[≠] (0:ℂ)) (𝓝 x) := by
    apply tendsto_pi_nhds.mpr; intro k
    by_cases e : k=j
    · subst k; simp [g,zero]
    by_cases eq : x k=0
    · simp [g,e,eq]; exact tendsto_id.mono_left nhdsWithin_le_nhds
    · simp [g,e,eq]
  have op : IsOpen (polyDisc r : Set (Vec d)) := by rw [polyDisc_eq_ball rp]; exact isOpen_ball
  have eq : (fun s => f (g s)) =ᶠ[𝓝[≠] (0:ℂ)] (fun _ => 0) := by
    filter_upwards [gt.eventually (op.mem_nhds hx),self_mem_nhdsWithin (s:=({0}:Set ℂ)ᶜ)]
      with s hg ns
    apply van _ hg (by simp [g]); intro k ne
    by_cases q : x k=0
    · simpa [g,ne,q] using (show s ≠ 0 from ns)
    · simp [g,ne,q]
  exact tendsto_nhds_unique ((c.continuousAt (op.mem_nhds hx)).tendsto.comp gt)
    (tendsto_const_nhds.congr' eq.symm)

/-- If all generic divisor residues of this normalized volume vanish, its
unnormalized coefficient is locally bounded at the full crossing, even
when residues were only tested away from all the other components. -/
theorem unnormalizedVolume_bounded (P : Matrix (Fin d) (Fin n) ℂ) (C : Rows n d)
    (u : Fin n → Vec d → ℂ) (an : ∀ i, AnalyticAt ℂ (u i) 0) (nz : ∀ i, u i 0 ≠ 0)
    (J : Finset (Fin d))
    (zero : ∀ᶠ z in 𝓝 (0:Vec d), ∀ j ∈ J, z j=0 →
      (∀ k, k ≠ j → z k ≠ 0) → normedVolume P C u z = 0) :
    ∃ M : ℝ, ∀ᶠ z in 𝓝 (0:Vec d), (∀ j ∈ J, z j ≠ 0) →
      ‖normedVolume P C u z / ∏ j ∈ J, z j‖ ≤ M := by
  let f := normedVolume P C u
  have h : ∀ᶠ z in 𝓝 (0:Vec d), DifferentiableAt ℂ f z := by
    apply ((eventually_all.mpr fun i => (an i).eventually_analyticAt).and
      (eventually_all.mpr fun i => (an i).continuousAt.tendsto.eventually_ne (nz i))).mono
    exact fun t h => normedVolume_diff P C u t h.1 h.2
  let M := ‖f 0‖+1
  have hb : ∀ᶠ z in 𝓝 (0:Vec d), ‖f z‖ < M :=
    h.self_of_nhds.continuousAt.norm.eventually_lt continuousAt_const (by dsimp [M]; linarith)
  obtain ⟨r,rp,hr⟩ := Metric.mem_nhds_iff.mp (h.and (hb.and zero))
  rw [← polyDisc_eq_ball rp] at hr
  have hd : DifferentiableOn ℂ f (polyDisc r) := fun z hz => (hr hz).1.differentiableWithinAt
  have van (j) (hj : j∈J) := dense_face_zero rp f hd.continuousOn j (fun z hz => (hr hz).2.2 j hj)
  refine ⟨M/r^J.card,?_⟩
  have hood : polyDisc r ∈ 𝓝 (0 : Vec d) := by rw [polyDisc_eq_ball rp]; exact ball_mem_nhds _ rp
  filter_upwards [hood] with z hz
  exact bounded_after_divisors rp f hd (fun y hy => (hr hy).2.1.le) J van _ hz

end EAC.ResultI.StrictCone
end
