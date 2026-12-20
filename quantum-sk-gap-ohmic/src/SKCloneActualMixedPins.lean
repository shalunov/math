module
public import SKClonePanelPhysicalTilt
public import SKClonePanelSmoothing
public import SKUnitJoint

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Classical BigOperators
namespace SK

structure ClonePinEntry (R : Type*) where
  r₁ : R
  r₂ : R
  a : ℝ
  b : ℝ
  c : ℝ
  e : ℝ
  t : ℝ
  s : ℝ
  left_mem : t ∈ Icc a b
  right_mem : s ∈ Icc c e
  κ : Measure (ℝ×ℝ)
  κ_probability : IsProbabilityMeasure κ
  κ_support : ∀ᵐ x ∂κ,x.1∈Icc a b ∧ x.2∈Icc c e

variable {n : ℕ} {R ι : Type*} [Fintype ι]

def clonePanelRaw (E : ClonePinEntry R) (p : R→History n) : ℝ :=
  crossQ 1 (p E.r₁) (p E.r₂) (E.t,E.s)

def clonePanelSmooth (E : ClonePinEntry R) (p : R→History n) : ℝ :=
  ∫ x,crossQ 1 (p E.r₁) (p E.r₂) x ∂E.κ

def clonePanelBad (E : ι→ClonePinEntry R) (p0 : ℝ) : Set (R→History n) :=
  ⋃ i, {p | p0<(Jumps (Ioc (E i).a (E i).b) (p (E i).r₁):ℝ)} ∪
    {p | p0<(Jumps (Ioc (E i).c (E i).e) (p (E i).r₂):ℝ)}

theorem clonePanel_pair_joint (E : ClonePinEntry R) :
    Measurable (fun z : (R→History n)×(ℝ×ℝ) => crossQ 1 (z.1 E.r₁) (z.1 E.r₂) z.2) := by
  unfold crossQ overlap
  simp only [one_mul]
  have h₁ : Measurable (fun z : (R→History n)×(ℝ×ℝ)=>(z.1 E.r₁,z.2.1)) :=
    ((measurable_pi_apply E.r₁).comp measurable_fst).prodMk measurable_snd.fst
  have h₂ : Measurable (fun z : (R→History n)×(ℝ×ℝ)=>(z.1 E.r₂,z.2.2)) :=
    ((measurable_pi_apply E.r₂).comp measurable_fst).prodMk measurable_snd.snd
  apply Measurable.div_const
  apply Finset.measurable_fun_sum
  intro i _
  exact ((spin_joint n i).comp h₁).mul ((spin_joint n i).comp h₂)

theorem clonePanel_bad_meas (E : ι→ClonePinEntry R) (p0 : ℝ) :
    MeasurableSet (clonePanelBad (n:=n) E p0) := by
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.union
  · exact measurableSet_lt measurable_const ((measurable_of_countable (fun k : ℕ=>(k:ℝ))).comp
      ((jumps_meas measurableSet_Ioc).comp (measurable_pi_apply (E i).r₁)))
  · exact measurableSet_lt measurable_const ((measurable_of_countable (fun k : ℕ=>(k:ℝ))).comp
      ((jumps_meas measurableSet_Ioc).comp (measurable_pi_apply (E i).r₂)))

theorem clonePanelRaw_meas (E : ClonePinEntry R) : Measurable (clonePanelRaw (n:=n) E) := by
  change Measurable (fun p : R→History n=>crossQ 1 (p E.r₁) (p E.r₂) (E.t,E.s))
  unfold crossQ overlap
  simp only [one_mul]
  apply Measurable.div_const
  apply Finset.measurable_fun_sum
  intro i _
  exact ((spin_m i E.t).comp (measurable_pi_apply E.r₁)).mul
    ((spin_m i E.s).comp (measurable_pi_apply E.r₂))

theorem clonePanelSmooth_meas (E : ClonePinEntry R) : Measurable (clonePanelSmooth (n:=n) E) := by
  have := E.κ_probability
  exact (clonePanel_pair_joint (n:=n) E).stronglyMeasurable.integral_prod_right.measurable

/-- Joint finite marked overlap monomials in the exact original
    product path law: the replacement by simultaneous short-window
    means has an explicit bounded contribution off the good event.
    No independent marginal limit or scalar cascade law is assumed. -/
theorem clone_actual_mixed_pins_event_bound [Fintype R]
    {Γ β a ε : ℝ} (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n) (hε : 0≤ε)
    (K : Kern) (g : Sample n) (E : ι→ClonePinEntry R) (k : ι→ℕ) :
    let μ := Measure.pi (fun _ : R=>clonePanelMarked Γ β a K g)
    |(∫ p,∏ i,clonePanelRaw (E i) p ^ k i ∂μ) -
      (∫ p,∏ i,clonePanelSmooth (E i) p ^ k i ∂μ)| ≤
      4*ε*(∑ i,(k i:ℝ)) + 2*μ.real (clonePanelBad E (n*ε)) := by
  intro μ
  have hprob : IsProbabilityMeasure (clonePanelMarked Γ β a K g) := clone_panel_marked_probability hΓ hβ a K g
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hv : ∀ᵐ p ∂clonePanelMarked Γ β a K g, valid β 0 p.count p.tape :=
    ae_mono (clone_panel_marked_domination hΓ hβ a K g) <|
      Measure.ae_smul_measure (original_valid_tapes_ae (energy g) Γ β) _
  have hvalid : ∀ᵐ p ∂μ,∀ j : R,valid β 0 (p j).count (p j).tape := by
    rw [ae_all_iff]; intro j
    exact (measurePreserving_eval (fun _ : R=>clonePanelMarked Γ β a K g) j).quasiMeasurePreserving.ae hv
  let F (p : R→History n) := ∏ i,clonePanelRaw (E i) p ^ k i
  let G (p : R→History n) := ∏ i,clonePanelSmooth (E i) p ^ k i
  let D : ℝ := 4*ε*(∑ i,(k i:ℝ))
  let A : Set (R→History n) := clonePanelBad E (n*ε)
  have hA : MeasurableSet A := clonePanel_bad_meas E _
  have hD : 0≤D := by dsimp [D]; positivity
  have hF (p : R→History n) (i : ι) : |clonePanelRaw (E i) p|≤1 :=
    cross_cap 1 (p (E i).r₁) (p (E i).r₂) ((E i).t,(E i).s)
  have hG (p : R→History n) (i : ι) : |clonePanelSmooth (E i) p|≤1 := by
    have := (E i).κ_probability
    exact clone_pin_smear_cap (E i).κ (p (E i).r₁) (p (E i).r₂)
  have hFc (p : R→History n) : |F p|≤1 := by
    change |∏ i,clonePanelRaw (E i) p ^ k i|≤1
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _=>abs_nonneg _) (fun i _=>by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hF p i))
  have hGc (p : R→History n) : |G p|≤1 := by
    change |∏ i,clonePanelSmooth (E i) p ^ k i|≤1
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _=>abs_nonneg _) (fun i _=>by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hG p i))
  have hFi : Integrable F μ := (integrable_const (1:ℝ)).mono'
    ((Finset.measurable_fun_prod _ (fun i _=>(clonePanelRaw_meas (n:=n) (E i)).pow_const (k i))).aestronglyMeasurable)
    (Eventually.of_forall fun p=>by rw [Real.norm_eq_abs]; exact hFc p)
  have hGi : Integrable G μ := (integrable_const (1:ℝ)).mono'
    ((Finset.measurable_fun_prod _ (fun i _=>(clonePanelSmooth_meas (n:=n) (E i)).pow_const (k i))).aestronglyMeasurable)
    (Eventually.of_forall fun p=>by rw [Real.norm_eq_abs]; exact hGc p)
  have hh : ∀ᵐ p ∂μ, |F p-G p|≤D+A.indicator (fun _=>(2:ℝ)) p := by
    filter_upwards [hvalid] with p hp
    by_cases ha : p∈A
    · rw [indicator_of_mem ha]
      exact ((abs_sub _ _).trans (add_le_add (hFc p) (hGc p))).trans (by linarith only [hD])
    · rw [indicator_of_notMem ha,add_zero]
      have hc (i : ι) :
          |clonePanelRaw (E i) p-clonePanelSmooth (E i) p|≤4*ε := by
        have h₁ : (Jumps (Ioc (E i).a (E i).b) (p (E i).r₁):ℝ)≤n*ε := by
          apply le_of_not_gt; intro hz
          exact ha (mem_iUnion.mpr ⟨i,Or.inl hz⟩)
        have h₂ : (Jumps (Ioc (E i).c (E i).e) (p (E i).r₂):ℝ)≤n*ε := by
          apply le_of_not_gt; intro hz
          exact ha (mem_iUnion.mpr ⟨i,Or.inr hz⟩)
        have := (E i).κ_probability
        refine (clone_pin_smear_le (E i).κ (E i).left_mem (E i).right_mem (E i).κ_support
          (p (E i).r₁) (p (E i).r₂) (hp _) (hp _)).trans ?_
        have hx (v : ℝ) (hv : v≤n*ε) : 2*v/n≤2*ε := by
          apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
          linarith only [mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ)≤2),
            show 2*(n*ε)=2*ε*n from by ring]
        linarith only [hx _ h₁,hx _ h₂]
      refine (clone_mixed_powers_modulus _ _ k (hF p) (hG p)).trans ?_
      change _ ≤ 4*ε*(∑ i,(k i:ℝ))
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _=>by rw [mul_comm (4*ε)]; exact mul_le_mul_of_nonneg_left (hc i) (Nat.cast_nonneg _))
  change |(∫ p,F p ∂μ)-(∫ p,G p ∂μ)|≤D+2*μ.real A
  rw [← integral_sub hFi hGi,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hi : Integrable (fun p=>D+A.indicator (fun _=>(2:ℝ)) p) μ :=
    (integrable_const D).add ((integrable_const (2:ℝ)).indicator hA)
  have hle := integral_mono_ae (hFi.sub hGi).norm hi (hh.mono (fun p hp=>by
    change ‖F p-G p‖≤D+A.indicator (fun _=>(2:ℝ)) p
    rwa [Real.norm_eq_abs]))
  have hs : (∫ p,D+A.indicator (fun _=>(2:ℝ)) p ∂μ)=D+2*μ.real A := by
    rw [integral_add (f:=fun _=>D) (g:=A.indicator (fun _=>(2:ℝ))) (integrable_const D)
      ((integrable_const (2:ℝ)).indicator hA),integral_const,probReal_univ,one_smul,
      integral_indicator_const _ hA,smul_eq_mul,mul_comm (μ.real A)]
  exact hle.trans_eq hs

end SK
end
end
#print axioms SK.clone_actual_mixed_pins_event_bound
