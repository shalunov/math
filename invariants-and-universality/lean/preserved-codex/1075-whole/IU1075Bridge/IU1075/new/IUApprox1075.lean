import IUFiniteMoves1075
import IU1073Actual

/-! Approximate the orbit edges of a Følner action by Borel maps with finite fibers.
Use a finite coloring that separates almost all finite neighborhoods. -/
namespace IU1075.CFW
open MeasureTheory Filter Finset
open InvariantsUniversality.InvariantChoice.FiniteSlices (cantor_presentation_1073)
open scoped Classical
noncomputable section
variable {A X C : Type} [Group A] [Countable A] [MulAction A X] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableConstSMul A X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem measurable_clash [MeasurableSpace C] [MeasurableEq C]
    (F : Finset A) {c : X → C} (mc : Measurable c) (g : A) :
    Measurable (clash F c g) := by
  unfold clash
  refine Measurable.exists fun a => measurable_const.and
    (Measurable.exists fun b => measurable_const.and ?_)
  have ma : Measurable (fun x : X => a • x) := measurable_id.const_smul a
  have mb : Measurable (fun x : X => b • g • x) := (measurable_id.const_smul g).const_smul b
  exact ((mc.comp ma).eq (mc.comp mb)).and (ma.eq mb).not

theorem coloring (F E : Finset A) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (c : X → Fin n → Bool), Measurable c ∧
      ∀ g ∈ E, μ.real {x | clash F c g x} < δ := by
  obtain ⟨D,_,⟨d⟩⟩ := cantor_presentation_1073 X
  let c (n : ℕ) (x : X) (i : Fin n) := (d x).val i.val
  have mc (n : ℕ) : Measurable (c n) := measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply i.val).comp (measurable_subtype_coe.comp d.measurable)
  suffices ∀ᶠ n in atTop, ∀ g ∈ E, μ.real {x | clash F (c n) g x} < δ by
    obtain ⟨n,hn⟩ := this.exists
    exact ⟨n,c n,mc n,hn⟩
  apply E.eventually_all.mpr
  intro g _
  let B (n : ℕ) := {x | clash F (c n) g x}
  have anti : Antitone B := by
    rintro i j hij x ⟨a,ha,b,hb,e,ne⟩
    exact ⟨a,ha,b,hb,funext fun k => congrFun e (Fin.castLE hij k),ne⟩
  have empty : (⋂ n, B n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have ev (y z : X) : ∀ᶠ n in atTop, c n y = c n z → y = z := by
      by_cases h : y = z
      · exact Eventually.of_forall fun _ _ => h
      have hn : (d y).val ≠ (d z).val := fun e => h (d.injective (Subtype.ext e))
      obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
      exact (eventually_ge_atTop (k+1)).mono fun n hn' e =>
        (hk (congrFun e ⟨k,hn'⟩)).elim
    obtain ⟨n,hn⟩ := (F.eventually_all.mpr fun a _ =>
      F.eventually_all.mpr fun b _ => ev (a • x) (b • g • x)).exists
    obtain ⟨a,ha,b,hb,e,ne⟩ := Set.mem_iInter.mp hx n
    exact ne (hn a ha b hb e)
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (measurable_clash F (mc n) g).setOf.nullMeasurableSet) anti
    ⟨0,measure_ne_top _ _⟩
  rw [empty,measure_empty] at ht
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.toReal_zero] at hr
  exact hr.eventually_lt_const hδ

omit [Countable A] [MulAction A X] [StandardBorelSpace X] [MeasurableConstSMul A X] in
theorem coin_integral {p : X → Prop} (hp : Measurable p) :
    Integrable (fun x => coin (p x)) μ ∧
    (∫ x, coin (p x) ∂μ) = μ.real {x | p x} := by
  have e : (fun x => coin (p x)) = {x | p x}.indicator (1 : X → ℝ) := by
    ext x
    by_cases h : p x <;> simp [coin,Set.indicator,h]
  rw [e]
  exact ⟨(integrable_const 1).indicator hp.setOf, integral_indicator_one hp.setOf⟩

def loss (s : X → X) (g : A) := μ.real {x | s x ≠ s (g • x)}
def cost (E : Finset A) (s : X → X) := ∑ g ∈ E, loss μ s g

omit [Countable A] in
theorem bad_integral {s : X → X} (ms : Admissible A s) (g : A) :
    Integrable (bad s g) μ ∧ (∫ x, bad s g x ∂μ) = loss μ s g :=
  coin_integral μ (ms.1.eq (ms.1.comp (measurable_id.const_smul g))).not

theorem integrated [Fintype C] [MeasurableSpace C] [MeasurableEq C]
    (F : Finset A) {c : X → C} (mc : Measurable c) (g : A)
    {s : X → X} (ms : Admissible A s)
    (u : C × ℕ → X → X) (hu : ∀ z, Admissible A (u z) ∧ Patches F c s z (u z)) :
    (∑ z ∈ labels F C, loss μ (u z) g) + (F.card : ℝ) * loss μ s g ≤
      ((labels F C).card : ℝ) * loss μ s g + 2 * ((F.card : ℝ) - (overlap F g).card)
        + F.card * μ.real {x | clash F c g x} := by
  have h := bad_integral μ ms g
  have hm (z) (_ : z ∈ labels F C) := (bad_integral μ (hu z).1 g).1
  have hcl := coin_integral μ (measurable_clash F mc g)
  have h1 := integrable_finsetSum (labels F C) hm
  have h2 := h.1.const_mul (F.card : ℝ)
  have h3 := h.1.const_mul ((labels F C).card : ℝ)
  have h4 := integrable_const (μ := μ) (2 * ((F.card : ℝ) - (overlap F g).card))
  have h5 := hcl.1.const_mul (F.card : ℝ)
  have le := integral_mono (h1.add h2) ((h3.add h4).add h5)
    (patch_sum F c s g u (fun z => (hu z).2))
  simp only [Pi.add_apply] at le
  have h34 : Integrable (fun x => ((labels F C).card : ℝ) * bad s g x +
      2 * ((F.card : ℝ) - (overlap F g).card)) μ := h3.add h4
  rw [integral_add h1 h2, integral_add h34 h5] at le
  simp only [
    integral_add h3 h4, integral_finsetSum _ hm, integral_const_mul, integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, h.2, hcl.2] at le
  simpa only [fun z => (bad_integral μ (hu z).1 g).2, loss, measureReal_def] using le

theorem approximate (amen : Amenable A) (E : Finset A) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : X → X, Admissible A s ∧ cost μ E s < ε := by
  let δ := ε / (4 * (E.card + 1 : ℝ))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨F,hF,bd⟩ := amen E δ hd
  obtain ⟨n,c,mc,sep⟩ := coloring μ F E δ hd
  let P := labels F (Fin n → Bool)
  let V := cost μ E '' {s : X → X | Admissible A s}
  have hV : V.Nonempty := by
    refine ⟨_,id,⟨measurable_id,?_,fun _ => MulAction.mem_orbit_self _⟩,rfl⟩
    intro y
    exact Set.finite_singleton y
  have low : BddBelow V := by
    refine ⟨0,?_⟩
    rintro _ ⟨s,_,rfl⟩
    exact sum_nonneg fun _ _ => measureReal_nonneg
  have hf : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr hF
  have gap : 0 < (F.card : ℝ) * δ / (P.card + 1 : ℝ) := by positivity
  obtain ⟨_,⟨s,ms,rfl⟩,hs⟩ := exists_lt_of_csInf_lt hV (lt_add_of_pos_right (sInf V) gap)
  choose u hu using fun z => patch hF mc (show Admissible A s from ms) z
  have p1 : (P.card : ℝ) * cost μ E s <
      (∑ z ∈ P, cost μ E (u z)) + F.card * δ := by
    have hh : (cost μ E s - sInf V) * (P.card + 1 : ℝ) < F.card * δ :=
      (lt_div_iff₀ (by positivity)).mp (by linarith)
    have ll : ∑ _z ∈ P, sInf V ≤ ∑ z ∈ P, cost μ E (u z) :=
      sum_le_sum fun z _ => csInf_le low ⟨u z,(hu z).1,rfl⟩
    rw [sum_const,nsmul_eq_mul] at ll
    nlinarith [show sInf V ≤ cost μ E s from csInf_le low ⟨s,ms,rfl⟩]
  have pe (g) (hg : g ∈ E) :
      (∑ z ∈ P, loss μ (u z) g) + F.card * loss μ s g ≤
        P.card * loss μ s g + 3 * F.card * δ := by
    have t := integrated μ F mc g ms u hu
    change (∑ z ∈ P, loss μ (u z) g) + _ ≤ (P.card : ℝ) * _ + _ + _ at t
    nlinarith [bd g hg, mul_lt_mul_of_pos_left (sep g hg) hf]
  have tt := sum_le_sum pe
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const,
    nsmul_eq_mul, sum_comm] at tt
  have de : δ * (4 * (E.card + 1 : ℝ)) = ε := div_mul_cancel₀ _ (by positivity)
  have dl : δ + E.card * (3 * δ) < ε := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) E.card) hd.le]
  refine ⟨s,ms,?_⟩
  unfold cost at p1 ⊢
  nlinarith [mul_lt_mul_of_pos_left dl hf]

end
end IU1075.CFW
