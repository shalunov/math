module
public import IU1183Shear
import all IU1183Localized
import Mathlib.Topology.MetricSpace.Contracting
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000

open scoped NNReal

/-- Horizontal translation, localized in the domain, with a switch on
the parameter. Inversion uses a single contraction constant. -/
theorem hilbert_switch (H : Type u) [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (R : Set (H × H)) (hR : ∀ x, R ∈ 𝓝 (x,x)) :
    ∃ D : Set (H × H), (∀ x, D ∈ 𝓝 (x,x)) ∧
    ∀ (a b : H → H), Continuous a → Continuous b → (∀ z, (a z,b z) ∈ D) →
    ∀ l : H → ℝ, Continuous l → (∀ z, l z ∈ Icc (0:ℝ) 1) →
    ∃ T : (H × H) ≃ₜ (H × H), (∀ x, (T x).2 = x.2) ∧
      (∀ z, l z = 1 → T (a z,z) = (b z,z)) ∧ (∀ x, (x.1,(T x).1) ∈ R) ∧
      (∀ x, l x.2 = 0 → T x = x) := by
  obtain ⟨r,hr,pr,close⟩ := move_radius R hR
  have op : IsOpen {p : H × H | dist p.1 p.2 < r p.1 / 2} :=
    isOpen_lt (continuous_fst.dist continuous_snd) ((hr.comp continuous_fst).div_const _)
  refine ⟨_,fun x => op.mem_nhds (show dist x x < r x / 2 by rw [dist_self]; exact half_pos (pr x)),?_⟩
  intro a b ca cb near l cl hl
  let v (z : H) := l z • (b z - a z)
  have cv : Continuous v := cl.smul (cb.sub ca)
  have small (z : H) : ‖v z‖ ≤ r (a z) / 2 := by
    unfold v
    rw [norm_smul_of_nonneg (hl z).1]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hl z).2).trans
    rw [← dist_eq_norm,dist_comm]
    exact le_of_lt (near z)
  let c (z x : H) := max (1 - dist x (a z) / r (a z)) 0
  have cc : Continuous fun p : H × H => c p.2 p.1 :=
    (continuous_const.sub ((continuous_fst.dist (ca.comp continuous_snd)).div
      (hr.comp (ca.comp continuous_snd)) (fun _ => (pr _).ne'))).max continuous_const
  let F (p : H × H) (x : H) := p.1 - c p.2 x • v p.2
  have hF (p : H × H) : ContractingWith (1/2) (F p) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    unfold F
    rw [dist_eq_norm,sub_sub_sub_cancel_left,← sub_smul,norm_smul,Real.norm_eq_abs]
    have h : |c p.2 y - c p.2 x| ≤ dist x y / r (a p.2) := by
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [sub_sub_sub_cancel_left,← sub_div,abs_div,abs_of_pos (pr _)]
      exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) (pr _).le
    refine (mul_le_mul h (small _) (norm_nonneg _) (div_nonneg dist_nonneg (pr _).le)).trans ?_
    push_cast
    have e := (pr (a p.2)).ne'
    exact le_of_eq (by field_simp)
  let u (p : H × H) := ContractingWith.fixedPoint (F p) (hF p)
  have hu (p) : F p (u p) = u p := (hF p).fixedPoint_isFixedPt
  have cu : Continuous u := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have cq : Continuous (fun q => F q (u p)) :=
      continuous_fst.sub ((cc.comp (continuous_const.prodMk continuous_snd)).smul
        (cv.comp continuous_snd))
    have lim : Tendsto (fun q => dist (u p) (F q (u p)) / (1 - ((1/2 : ℝ≥0) : ℝ)))
        (𝓝 p) (𝓝 0) := by
      have h := (((continuous_const (y := u p)).dist cq).div_const (1 - ((1/2 : ℝ≥0) : ℝ))).tendsto p
      simpa only [hu,dist_self,zero_div] using h
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun _ => dist_nonneg) (fun q => (dist_comm (u q) (u p)).trans_le
        ((hF q).dist_fixedPoint_le (u p)))
  let T : (H × H) ≃ₜ (H × H) :=
    { toFun := fun p => (p.1 + c p.2 p.1 • v p.2,p.2)
      invFun := fun p => (u p,p.2)
      left_inv := by
        intro p
        refine Prod.ext (Eq.symm ((hF _).fixedPoint_unique ?_)) rfl
        exact add_sub_cancel_right _ _
      right_inv := by
        intro p
        refine Prod.ext ?_ rfl
        have h : p.1 - c p.2 (u p) • v p.2 = u p := hu p
        exact (eq_add_of_sub_eq h).symm
      continuous_toFun := (continuous_fst.add (cc.smul (cv.comp continuous_snd))).prodMk continuous_snd
      continuous_invFun := cu.prodMk continuous_snd }
  refine ⟨T,fun _ => rfl,?_,?_,?_⟩
  · intro z hz
    change (a z + c z (a z) • v z,z) = _
    simp [c,v,hz]
  · rintro ⟨x,z⟩
    change (x,x + c z x • v z) ∈ R
    by_cases h : dist x (a z) < r (a z)
    · have b : c z x ≤ 1 := max_le
        (sub_le_self _ (div_nonneg dist_nonneg (pr _).le)) zero_le_one
      have d : dist x (x + c z x • v z) ≤ r (a z) / 2 := by
        rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg (le_max_right _ _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) b).trans (small z)
      rw [dist_comm] at h
      exact close (a z) _ _ (by linarith [pr (a z)]) (by linarith [pr (a z),dist_triangle (a z) x (x + c z x • v z)])
    · have e : c z x = 0 :=
        max_eq_right (sub_nonpos.mpr ((one_le_div (pr _)).mpr (not_lt.mp h)))
      rw [e,zero_smul,add_zero]
      exact mem_of_mem_nhds (hR _)
  · intro p hp
    change (p.1 + c p.2 p.1 • v p.2,p.2) = p
    simp [v,hp]

theorem hilbert_motion (H : Type u) [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (R : Set (H × H)) (hR : ∀ x, R ∈ 𝓝 (x,x)) :
    ∃ D : Set (H × H), (∀ x, D ∈ 𝓝 (x,x)) ∧
    ∀ (a b : H → H), Continuous a → Continuous b → (∀ z, (a z,b z) ∈ D) →
    ∃ T : (H × H) ≃ₜ (H × H), (∀ x, (T x).2 = x.2) ∧
      (∀ z,T (a z,z) = (b z,z)) ∧ ∀ x,(x.1,(T x).1) ∈ R := by
  obtain ⟨D,hD,s⟩ := hilbert_switch H R hR
  refine ⟨D,hD,fun a b ca cb e => ?_⟩
  obtain ⟨T,ht,he,hc,_⟩ := s a b ca cb e (fun _ => 1) continuous_const
    (fun _ => ⟨zero_le_one,le_rfl⟩)
  exact ⟨T,ht,fun z => he z rfl,hc⟩

#print axioms hilbert_switch
#print axioms hilbert_motion
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

