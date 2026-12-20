module
public import SKCloneActualMixedPinTail

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {n : ℕ} {R I : Type*} [Fintype R] [Fintype I]

set_option linter.unusedSectionVars false in
theorem clone_panel_good_pin_error {β ε : ℝ} (hn : 0<n) (E : I→ClonePinEntry R)
    (p : R→History n) (hp : ∀ r,valid β 0 (p r).count (p r).tape)
    (hb : p∉clonePanelBad E (n*ε)) (i : I) :
    |clonePanelRaw (E i) p-clonePanelSmooth (E i) p|≤4*ε := by
  have ha : (Jumps (Ioc (E i).a (E i).b) (p (E i).r₁):ℝ)≤n*ε :=
    le_of_not_gt (fun h=>hb (mem_iUnion.mpr ⟨i,Or.inl h⟩))
  have hc : (Jumps (Ioc (E i).c (E i).e) (p (E i).r₂):ℝ)≤n*ε :=
    le_of_not_gt (fun h=>hb (mem_iUnion.mpr ⟨i,Or.inr h⟩))
  have := (E i).κ_probability
  refine (clone_pin_smear_le (E i).κ (E i).left_mem (E i).right_mem (E i).κ_support
    (p (E i).r₁) (p (E i).r₂) (hp _) (hp _)).trans ?_
  have hh (v : ℝ) (hv : v≤n*ε) : 2*v/n≤2*ε := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
    linarith only [mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ)≤2),
      show 2*(n*ε)=2*ε*n from by ring]
  linarith only [hh _ ha,hh _ hc]

/-- Simultaneous conditional reflection reads a negative-part witness,
not a polynomial. The true coupled pin/smear bound applies to any
bounded measurable test on the finite cube with an L1 modulus. -/
theorem clone_actual_joint_pin_test {Γ β a ε u η M L : ℝ}
    (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n) (hε : 0≤ε) (hu : 0≤u) (hL : 0≤L)
    (K : Kern) (g : Sample n) (E : I→ClonePinEntry R) (F : (I→ℝ)→ℝ)
    (hFm : Measurable F) (hM : ∀ x, (∀ i,|x i|≤1)→|F x|≤M)
    (hF : ∀ x y,(∀ i,|x i|≤1)→(∀ i,|y i|≤1)→
      |F x-F y|≤L*∑ i,|x i-y i|)
    (ha : ∀ i,0≤(E i).a ∧ (E i).a≤(E i).b ∧ (E i).b≤β)
    (hc : ∀ i,0≤(E i).c ∧ (E i).c≤(E i).e ∧ (E i).e≤β)
    (hLeft : ∀ i,2*(‖K‖+|a|)+Γ*((E i).b-(E i).a)*(Real.exp (u+1)-1)+η≤u*ε)
    (hRight : ∀ i,2*(‖K‖+|a|)+Γ*((E i).e-(E i).c)*(Real.exp (u+1)-1)+η≤u*ε) :
    let μ := Measure.pi (fun _ : R=>clonePanelMarked Γ β a K g)
    |(∫ p,F (fun i=>clonePanelRaw (E i) p) ∂μ) -
      (∫ p,F (fun i=>clonePanelSmooth (E i) p) ∂μ)| ≤
      4*ε*L*(Fintype.card I:ℝ)+4*M*(Fintype.card I:ℝ)*Real.exp (1-n*η) := by
  intro μ
  have hprob : IsProbabilityMeasure (clonePanelMarked Γ β a K g) := clone_panel_marked_probability hΓ hβ a K g
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hv : ∀ᵐ p ∂clonePanelMarked Γ β a K g, valid β 0 p.count p.tape :=
    ae_mono (clone_panel_marked_domination hΓ hβ a K g) <|
      Measure.ae_smul_measure (original_valid_tapes_ae (energy g) Γ β) _
  have hvalid : ∀ᵐ p ∂μ,∀ j : R,valid β 0 (p j).count (p j).tape := by
    rw [ae_all_iff]; intro j
    exact (measurePreserving_eval (fun _ : R=>clonePanelMarked Γ β a K g) j).quasiMeasurePreserving.ae hv
  let P (p : R→History n) := F (fun i=>clonePanelRaw (E i) p)
  let Q (p : R→History n) := F (fun i=>clonePanelSmooth (E i) p)
  let D : ℝ := 4*ε*L*(Fintype.card I:ℝ)
  let A : Set (R→History n) := clonePanelBad E (n*ε)
  have hA : MeasurableSet A := clonePanel_bad_meas E _
  have hD : 0≤D := by dsimp [D]; positivity
  have hMp : 0≤M := (abs_nonneg _).trans (hM (fun _=>0) (fun _=>by norm_num))
  have hP (p : R→History n) (i : I) : |clonePanelRaw (E i) p|≤1 :=
    cross_cap 1 (p (E i).r₁) (p (E i).r₂) ((E i).t,(E i).s)
  have hQ (p : R→History n) (i : I) : |clonePanelSmooth (E i) p|≤1 := by
    have := (E i).κ_probability
    exact clone_pin_smear_cap (E i).κ (p (E i).r₁) (p (E i).r₂)
  have hPi : Integrable P μ := (integrable_const M).mono'
    (hFm.comp (measurable_pi_lambda _ (fun i=>clonePanelRaw_meas (n:=n) (E i)))).aestronglyMeasurable
    (Eventually.of_forall fun p=>by rw [Real.norm_eq_abs];exact hM _ (hP p))
  have hQi : Integrable Q μ := (integrable_const M).mono'
    (hFm.comp (measurable_pi_lambda _ (fun i=>clonePanelSmooth_meas (n:=n) (E i)))).aestronglyMeasurable
    (Eventually.of_forall fun p=>by rw [Real.norm_eq_abs];exact hM _ (hQ p))
  have hh : ∀ᵐ p ∂μ, |P p-Q p|≤D+A.indicator (fun _=>2*M) p := by
    filter_upwards [hvalid] with p hp
    by_cases h : p∈A
    · rw [indicator_of_mem h]
      exact ((abs_sub _ _).trans (add_le_add (hM _ (hP p)) (hM _ (hQ p)))).trans (by linarith)
    · rw [indicator_of_notMem h,add_zero]
      refine (hF _ _ (hP p) (hQ p)).trans ?_
      have hb := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset I))=>
        clone_panel_good_pin_error hn E p hp h i)
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at hb
      exact (mul_le_mul_of_nonneg_left hb hL).trans_eq (by unfold D; ring)
  have hpq : |(∫ p,P p ∂μ)-(∫ p,Q p ∂μ)|≤D+2*M*μ.real A := by
    rw [← integral_sub hPi hQi,← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    have hi : Integrable (fun p=>D+A.indicator (fun _=>2*M) p) μ :=
      (integrable_const D).add ((integrable_const (2*M)).indicator hA)
    have hle := integral_mono_ae (hPi.sub hQi).norm hi (hh.mono (fun p hp=>by
      change ‖P p-Q p‖≤D+A.indicator (fun _=>2*M) p
      rwa [Real.norm_eq_abs]))
    have hs : (∫ p,D+A.indicator (fun _=>2*M) p ∂μ)=D+2*M*μ.real A := by
      rw [integral_add (f:=fun _=>D) (g:=A.indicator (fun _=>2*M)) (integrable_const _)
        ((integrable_const _).indicator hA),integral_const,probReal_univ,one_smul,
        integral_indicator_const _ hA,smul_eq_mul,mul_comm (μ.real A)]
    exact hle.trans_eq hs
  refine hpq.trans (add_le_add (show D≤4*ε*L*(Fintype.card I:ℝ) from le_rfl) ?_)
  have ht := clone_panel_bad_tail (a:=a) (ε:=ε) hΓ hβ hu K g E ha hc
  have hm : μ.real A ≤
      ∑ _ : I, (Real.exp (1-n*η)+Real.exp (1-n*η)) := by
    refine ht.trans (Finset.sum_le_sum (fun i _=>?_))
    refine add_le_add (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
    · nlinarith only [mul_le_mul_of_nonneg_left (hLeft i) (Nat.cast_nonneg n : (0:ℝ)≤n)]
    · nlinarith only [mul_le_mul_of_nonneg_left (hRight i) (Nat.cast_nonneg n : (0:ℝ)≤n)]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at hm
  exact (mul_le_mul_of_nonneg_left hm (by positivity : 0≤2*M)).trans_eq (by ring)

end SK
end
end
#print axioms SK.clone_panel_good_pin_error
#print axioms SK.clone_actual_joint_pin_test
