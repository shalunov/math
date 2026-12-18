module

public import FreePhysicalCircle

@[expose] public section

noncomputable section
open MeasureTheory Set Finset Filter
open scoped ENNReal Classical Topology

namespace Paper3.FreePair.Circle
abbrev clock (L : ℝ) := volume.restrict (Icc (0:ℝ) L)

theorem ae_coords_distinct (L : ℝ) (m : ℕ) :
    ∀ᵐ u : Fin m → ℝ ∂Measure.pi (fun _ => clock L), Function.Injective u := by
  cases m with
  | zero => exact ae_of_all _ (fun _ _ i => Fin.elim0 i)
  | succ m =>
    have hg : ∀ᵐ u : Fin (m+1) → ℝ ∂Measure.pi (fun _ => clock L), ∀ i j, i ≠ j → u i ≠ u j := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      by_cases hij : i = j
      · exact Eventually.of_forall (fun _ h => (h hij).elim)
      · obtain ⟨j',rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) i
        have hm := measurePreserving_piFinSuccAbove (fun _ => clock L) i
        have hn : ∀ᵐ v : ℝ × (Fin m → ℝ) ∂(clock L).prod (Measure.pi (fun _ => clock L)),
            v.1 ≠ v.2 j' := by
          have hmeas : MeasurableSet {v : ℝ × (Fin m → ℝ) | v.1 ≠ v.2 j'} := by
            have heq : MeasurableSet {v : ℝ × (Fin m → ℝ) | v.1 = v.2 j'} :=
              measurableSet_eq_fun measurable_fst ((measurable_pi_apply j').comp measurable_snd)
            exact heq.compl
          exact (Measure.ae_prod_iff_ae_ae hmeas).mpr
            (ae_of_all _ (fun x => (Measure.ae_eval_ne (fun _ => clock L) j' x).mono
              (fun u hu => Ne.symm hu)))
        exact (hm.quasiMeasurePreserving.ae hn).mono (fun u hu _ => hu)
    exact hg.mono (fun u hu i j hh => by_contra fun h => hu i j h hh)

theorem ae_cube_legal (L : ℝ) (k : ℕ) :
    ∀ᵐ u ∂cube L k, (∀ i, u i ∈ Ioo 0 L) ∧ Function.Injective u := by
  change ∀ᵐ u : Fin (2*k) → ℝ ∂Measure.pi (fun _ => clock L), _
  refine Eventually.and ?_ (ae_coords_distinct L _)
  apply eventually_all.mpr
  intro i
  have h : ∀ᵐ x ∂clock L, x ∈ Ioo 0 L := by
    change ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) L), x ∈ Ioo 0 L
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  exact Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin (2*k) => clock L) (i:=i) h

def legal (L : ℝ) (w : Loop) : Prop :=
  (∀ j : ℕ, j < 2*w.2.1 → w.2.2 j ∈ Ioo 0 L) ∧
  (∀ i j : ℕ, i < 2*w.2.1 → j < 2*w.2.1 → i ≠ j → w.2.2 i ≠ w.2.2 j)

private theorem measurable_imp {X : Type*} [MeasurableSpace X] {p q : X → Prop}
    (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x}) :
    MeasurableSet {x | p x → q x} := by
  have h : {x | p x → q x} = {x | p x}ᶜ ∪ {x | q x} := by ext x; simp [imp_iff_not_or]
  exact h ▸ hp.compl.union hq

theorem legal_meas (L : ℝ) : MeasurableSet {w | legal L w} := by
  have hm (j : ℕ) : Measurable (fun w : Loop => w.2.2 j) :=
    (measurable_pi_apply j).comp measurable_snd.snd
  have hn (i : ℕ) : MeasurableSet {w : Loop | i < 2*w.2.1} :=
    measurableSet_lt measurable_const (measurable_const.mul measurable_snd.fst)
  unfold legal
  refine MeasurableSet.inter ?_ ?_
  · change MeasurableSet {w : Loop | ∀ j : ℕ, j < 2*w.2.1 → w.2.2 j ∈ Ioo 0 L}
    have he : {w : Loop | ∀ j : ℕ, j < 2*w.2.1 → w.2.2 j ∈ Ioo 0 L} =
        ⋂ j : ℕ, {w : Loop | j < 2*w.2.1 → w.2.2 j ∈ Ioo 0 L} := by ext; simp
    rw [he]
    exact MeasurableSet.iInter (fun i => measurable_imp (hn i) ((hm i) measurableSet_Ioo))
  · change MeasurableSet {w : Loop | ∀ i j : ℕ, i < 2*w.2.1 → j < 2*w.2.1 → i ≠ j → w.2.2 i ≠ w.2.2 j}
    have he : {w : Loop | ∀ i j : ℕ, i < 2*w.2.1 → j < 2*w.2.1 → i ≠ j → w.2.2 i ≠ w.2.2 j} =
        ⋂ i : ℕ, ⋂ j : ℕ, {w : Loop | i < 2*w.2.1 → j < 2*w.2.1 → i ≠ j → w.2.2 i ≠ w.2.2 j} := by ext; simp
    rw [he]
    refine MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j => ?_))
    have hij : MeasurableSet {w : Loop | i ≠ j} := by by_cases h : i = j <;> simp [h]
    exact measurable_imp (hn i) (measurable_imp (hn j)
      (measurable_imp hij (measurableSet_eq_fun (hm i) (hm j)).compl))

theorem legal_encode (L : ℝ) (k : ℕ) (b : Bool) (u : Fin (2*k) → ℝ)
    (hi : ∀ i, u i ∈ Ioo 0 L) (hd : Function.Injective u) :
    legal L (encode k b u) := by
  constructor
  · intro j hj
    change (if h : j < 2*k then u ⟨j,h⟩ else 0) ∈ Ioo 0 L
    exact dif_pos hj ▸ hi ⟨j,hj⟩
  · intro i j hii hjj hij
    change (if h : i < 2*k then u ⟨i,h⟩ else 0) ≠ (if h : j < 2*k then u ⟨j,h⟩ else 0)
    have h₁ : i < 2*k := hii
    have h₂ : j < 2*k := hjj
    rw [dif_pos h₁,dif_pos h₂]
    intro h
    exact hij (congrArg Fin.val (hd h))

theorem normalized_legal (L Γ : ℝ) : ∀ᵐ w ∂normalized L Γ, legal L w := by
  unfold normalized
  apply Measure.ae_smul_measure
  unfold bare
  apply Measure.ae_sum_iff.mpr
  intro k
  apply Measure.ae_smul_measure
  apply ae_add_measure_iff.mpr
  have h (b : Bool) : ∀ᵐ w ∂(cube L k).map (encode k b), legal L w := by
    apply (ae_map_iff (encode_meas k b).aemeasurable (legal_meas L)).mpr
    exact (ae_cube_legal L k).mono (fun u hu => legal_encode L k b u hu.1 hu.2)
  exact ⟨h false,h true⟩

def loc (w : Loop) (j : Fin (2*w.2.1)) := w.2.2 j
theorem reencode_value (w : Loop) (t : ℝ) :
    value (encode w.2.1 w.1 (loc w)) t = value w t := by
  unfold value
  have h : (∑ j ∈ range (2*w.2.1), if (encode w.2.1 w.1 (loc w)).2.2 j ≤ t then 1 else 0 : ℕ) =
      ∑ j ∈ range (2*w.2.1), if w.2.2 j ≤ t then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp [encode,loc,hj']
  change xor w.1 (decide (((∑ j ∈ range (2*w.2.1), if (encode w.2.1 w.1 (loc w)).2.2 j ≤ t
    then 1 else 0 : ℕ) % 2=1))) = _
  rw [h]

theorem reencode_F (L r : ℝ) (w : Loop) :
    F L r (encode w.2.1 w.1 (loc w)) = F L r w := by
  simp only [F,pair,reencode_value]

theorem upper_and_ratio_ae {L Γ : ℝ} (hL : 0 < L) :
    ∀ᵐ w ∂normalized L Γ,
      (∀ r ∈ Icc 0 L, F L r w ≤ r * (2*w.2.1 : ℕ)) ∧
      Tendsto (fun r => F L r w / r) (𝓝[>] 0) (𝓝 ((2*w.2.1 : ℕ):ℝ)) := by
  filter_upwards [normalized_legal L Γ] with w hw
  have he (j : Fin (2*w.2.1)) : loc w j ∈ Ioo 0 L := hw.1 _ j.isLt
  have hd : Function.Injective (loc w) := by
    intro i j h
    apply Fin.ext
    by_contra hn
    exact hw.2 _ _ i.isLt j.isLt hn h
  constructor
  · intro r hr
    rw [← reencode_F L r w]
    exact upper _ _ _ hr he
  · have hh := ratio_limit w.2.1 w.1 (loc w) hL he hd
    apply hh.congr'
    exact Eventually.of_forall (fun r => congrArg (fun f : ℝ => f/r) (reencode_F L r w))

end Paper3.FreePair.Circle
#print axioms Paper3.FreePair.Circle.upper_and_ratio_ae

