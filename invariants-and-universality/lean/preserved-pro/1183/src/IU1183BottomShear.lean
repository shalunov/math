module
public import IU1183ControlledRim
@[expose] public section
open Set Function Filter Topology TopologicalSpace Metric
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183.Bottom
universe u v w
set_option maxHeartbeats 1400000
variable {Y : Type u} [TopologicalSpace Y] {X : Type v} [MetricSpace X]
  {V : Type w} [NormedAddCommGroup V]

theorem tolerance (U : Set (X × V)) (hu : IsOpen U) (hz : ∀ x, (x,0) ∈ U) :
    ∃ a : X → ℝ, Continuous a ∧ (∀ x, 0 < a x) ∧ ∀ x k, ‖k‖ ≤ 2 * a x → (x,k) ∈ U := by
  by_cases he : Uᶜ.Nonempty
  · let d (x : X) := infDist (x,0) Uᶜ
    have cd : Continuous d := (continuous_infDist_pt _).comp (continuous_id.prodMk continuous_const)
    have hd (x : X) : 0 < d x :=
      (hu.isClosed_compl.notMem_iff_infDist_pos he).mp (fun h => h (hz x))
    refine ⟨fun x => d x / 3,cd.div_const _,fun x => div_pos (hd x) (by norm_num),?_⟩
    intro x k hk
    by_contra hc
    have up : d x ≤ dist (x,0) (x,k) :=
      infDist_le_dist_of_mem (show (x,k) ∈ Uᶜ from hc)
    rw [dist_prod_same_left,dist_zero_left] at up
    linarith [hd x]
  exact ⟨fun _ => 1,continuous_const,fun _ => zero_lt_one,fun x k _ =>
    Classical.byContradiction (fun h => he ⟨(x,k),h⟩)⟩

variable [NormedSpace ℝ V]

/-- Conjugate a translation by a continuous family of involutions. At
full translation the stored code can be read back, and at zero
translation the two involutions cancel on the whole fiber. -/
theorem shear (h : PairMotion Y) (y₀ : Y)
    (b : Y → V) (cb : Continuous b) (bz : b y₀ = 0) (bn : ∀ y, ‖b y‖ ≤ 2)
    (r : V → Y) (cr : Continuous r) (rb : ∀ y, r (b y) = y)
    (a : X → ℝ) (ca : Continuous a) (pa : ∀ x, 0 < a x)
    (χ : X → ℝ) (cχ : Continuous χ) :
    ∃ T : (X × Y × V) ≃ₜ (X × Y × V),
      (∀ p, (T p).1 = p.1) ∧ (∀ x, T (x,y₀,0) = (x,y₀,0)) ∧
      (∀ p, χ p.1 = 0 → T p = p) ∧
      ∀ x, χ x = 1 → ∀ y, ∃ k, ‖k‖ ≤ 2 * a x ∧ T (x,y,0) = (x,y₀,k) := by
  obtain ⟨_,M,_,cm,mi,me,_⟩ := h univ (fun _ => univ_mem)
  let D := X × Y × V
  let A (p : D) : D :=
    (p.1,M (r ((a p.1)⁻¹ • p.2.2)) y₀ p.2.1,p.2.2)
  have cA : Continuous A := by
    have c : Continuous (fun p : D => r ((a p.1)⁻¹ • p.2.2)) :=
      cr.comp (((ca.comp continuous_fst).inv₀ (fun p => (pa p.1).ne')).smul continuous_snd.snd)
    exact continuous_fst.prodMk ((cm.comp
      (c.prodMk (continuous_const.prodMk continuous_snd.fst))).prodMk continuous_snd.snd)
  have iA : Involutive A := fun p => Prod.ext rfl (Prod.ext (mi _ _ _) rfl)
  let J : D ≃ₜ D := ⟨⟨A,A,iA,iA⟩,cA,cA⟩
  let d (p : D) := (χ p.1 * a p.1) • b p.2.1
  have cd : Continuous d := ((cχ.comp continuous_fst).mul (ca.comp continuous_fst)).smul
    (cb.comp continuous_snd.fst)
  let S : D ≃ₜ D :=
    { toFun p := (p.1,p.2.1,p.2.2 + d p)
      invFun p := (p.1,p.2.1,p.2.2 - d p)
      left_inv p := Prod.ext rfl (Prod.ext rfl (add_sub_cancel_right _ _))
      right_inv p := Prod.ext rfl (Prod.ext rfl (sub_add_cancel _ _))
      continuous_toFun := continuous_fst.prodMk
        (continuous_snd.fst.prodMk (continuous_snd.snd.add cd))
      continuous_invFun := continuous_fst.prodMk
        (continuous_snd.fst.prodMk (continuous_snd.snd.sub cd)) }
  have jz (x : X) (y : Y) : J (x,y,0) = (x,M y₀ y₀ y,0) := by
    have r0 : r 0 = y₀ := bz ▸ rb y₀
    change (x,M (r ((a x)⁻¹ • (0:V))) y₀ y,(0:V)) = _
    rw [smul_zero,r0]
  refine ⟨(J.trans S).trans J,fun _ => rfl,?_,?_,?_⟩
  · intro x
    have he : J (x,y₀,0) = (x,y₀,0) := by rw [jz,me]
    have hs : S (x,y₀,0) = (x,y₀,0) := by
      change (x,y₀,(0:V) + (χ x * a x) • b y₀) = _
      rw [bz,smul_zero,zero_add]
    change J (S (J (x,y₀,0))) = _
    rw [he,hs,he]
  · intro p hp
    have hs : S (J p) = J p := by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change (J p).2.2 + (χ p.1 * a p.1) • b (J p).2.1 = (J p).2.2
      rw [hp,zero_mul,zero_smul,add_zero]
    change J (S (J p)) = p
    rw [hs]
    exact iA p
  · intro x hx y
    let z := M y₀ y₀ y
    refine ⟨a x • b z,?_,?_⟩
    · rw [norm_smul_of_nonneg (pa x).le,mul_comm]
      exact mul_le_mul_of_nonneg_right (bn z) (pa x).le
    have hs : S (x,z,0) = (x,z,a x • b z) := by
      change (x,z,(0:V) + (χ x * a x) • b z) = _
      rw [hx,one_mul,zero_add]
    change J (S (J (x,y,0))) = _
    rw [jz,hs]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change M (r ((a x)⁻¹ • a x • b z)) y₀ z = y₀
    rw [inv_smul_smul₀ (pa x).ne',rb,me]

#print axioms tolerance
#print axioms shear
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.Bottom
end
