import PosPositive
import Mathlib.Probability.ConditionalProbability

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FD

variable {X : ℕ → Type} [∀ i, MeasurableSpace (X i)]
  {E : ∀ i, Setoid (X i)} {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]

/-- Select distinct exceptional indices. The unused coordinates impose no constraint. -/
theorem select_blocks_8102 (h : ¬ ∃ k, MeasureTail E μ k) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ A : ∀ i, Set (X i),
      (∀ i, MeasurableSet (A i)) ∧
      (∀ i x y, (E i).r x y → x ∈ A i → y ∈ A i) ∧
      (∀ i, μ i (A i) ≠ 0) ∧ (∀ n, μ (f n) (A (f n)) ≤ 2⁻¹) ∧
      ∀ i ∉ range f, A i = univ := by
  classical
  let P (i : ℕ) (S : Set (X i)) := MeasurableSet S ∧
    (∀ x y, (E i).r x y → x ∈ S → y ∈ S) ∧ μ i S ≠ 0 ∧ μ i S ≤ 2⁻¹
  have many (N : ℕ) : ∃ i > N, ∃ S, P i S := by
    have bad : ¬ MeasureTail E μ (N+1) := fun e => h ⟨_,e⟩
    unfold MeasureTail at bad
    push Not at bad
    obtain ⟨i,hi,S,hs,he,hp,hc⟩ := bad
    have sum : μ i S + μ i Sᶜ = 1 := (measure_add_measure_compl hs).trans measure_univ
    have half {a b : ℝ≥0∞} (hab : a ≤ b) (e : a + b = 1) : a ≤ 2⁻¹ := by
      rw [← one_div, ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_two]
      exact (add_le_add_right hab _).trans e.le
    refine ⟨i,hi,?_⟩
    rcases le_total (μ i S) (μ i Sᶜ) with l | l
    · exact ⟨S,hs,he,hp,half l sum⟩
    · exact ⟨Sᶜ,hs.compl,fun x y r hx hy => hx (he y x ((E i).iseqv.symm r) hy),
        hc,half l ((add_comm _ _).trans sum)⟩
  obtain ⟨f,hf,hP⟩ := Nat.exists_strictMono_subsequence many
  have aux (i : ℕ) : ∃ S : Set (X i), MeasurableSet S ∧
      (∀ x y, (E i).r x y → x ∈ S → y ∈ S) ∧ μ i S ≠ 0 ∧
      (i ∈ range f → μ i S ≤ 2⁻¹) ∧ (i ∉ range f → S = univ) := by
    by_cases e : i ∈ range f
    · obtain ⟨n,rfl⟩ := e
      obtain ⟨S,hm,he,hp,hl⟩ := hP n
      exact ⟨S,hm,he,hp,fun _ => hl,fun hn => (hn ⟨n,rfl⟩).elim⟩
    · exact ⟨univ,.univ,fun _ _ _ _ => trivial,by simp,fun a => (e a).elim,fun _ => rfl⟩
  choose A hm he hp hl hu using aux
  exact ⟨f,hf,A,hm,he,hp,fun n => hl _ ⟨n,rfl⟩,hu⟩

/-- A finite joint marginal is the normalized restriction to the joint box. -/
theorem finite_ac_8102 {A : ∀ i, Set (X i)}
    (hm : ∀ i, MeasurableSet (A i)) (hp : ∀ i, μ i (A i) ≠ 0)
    (B : Set ℕ) [Fintype B] :
    law (fun i => cond (μ i) (A i)) B ≪ law μ B := by
  have prob (i) : IsProbabilityMeasure (cond (μ i) (A i)) := cond_isProbabilityMeasure (hp i)
  unfold law
  rw [Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi]
  have e : Measure.pi (fun i : B => cond (μ i.val) (A i.val)) =
      cond (Measure.pi (fun i : B => μ i.val)) (univ.pi fun i : B => A i.val) := by
    refine Measure.pi_eq fun s _ => ?_
    rw [cond_apply (MeasurableSet.univ_pi fun i : B => hm i.val),
      ← Set.pi_inter_distrib, Measure.pi_pi, Measure.pi_pi,
      ENNReal.prod_inv_distrib (fun i _ _ _ _ => Or.inl (hp i.val)), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (cond_apply (hm i.val) _ _).symm
  rw [e]
  exact cond_absolutelyContinuous

/-- All selected constraints hold simultaneously under the new product.
The old product is bounded by a geometric sequence on their intersection. -/
theorem raw_box_8102 {A : ∀ i, Set (X i)} {f : ℕ → ℕ} (hf : StrictMono f)
    (hm : ∀ i, MeasurableSet (A i)) (hp : ∀ i, μ i (A i) ≠ 0)
    (hl : ∀ n, μ (f n) (A (f n)) ≤ 2⁻¹) :
    let R := univ.pi (fun i : (univ : Set ℕ) => A i.val)
    law (fun i => cond (μ i) (A i)) univ R = 1 ∧ law μ univ R = 0 := by
  classical
  have prob (i) : IsProbabilityMeasure (cond (μ i) (A i)) := cond_isProbabilityMeasure (hp i)
  let U := (univ : Set ℕ)
  let g : ℕ → U := fun n => ⟨f n,mem_univ _⟩
  have inj : Function.Injective g := fun _ _ e => hf.injective (congrArg Subtype.val e)
  let B (i : U) := A i.val
  constructor
  · unfold law
    rw [Measure.infinitePi_pi_univ _ (fun i => hm i.val)]
    simp only [cond_apply_self (hp _) (measure_ne_top _ _), tprod_one]
  · refine nonpos_iff_eq_zero.mp (ge_of_tendsto'
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.one_half_lt_one) fun n => ?_)
    let F := (Finset.range n).image g
    have card : F.card = n := (Finset.card_image_of_injective _ inj).trans (Finset.card_range n)
    calc
      law μ univ (univ.pi B) ≤ law μ univ (Set.pi (F : Set U) B) :=
        measure_mono (show univ.pi B ⊆ Set.pi (F : Set U) B from fun _ hx i _ => hx i (mem_univ _))
      _ = ∏ i ∈ F, μ i.val (B i) :=
        Measure.infinitePi_pi (fun i : U => μ i.val) (fun i _ => hm i.val)
      _ ≤ (2⁻¹ : ℝ≥0∞) ^ F.card := by
        apply Finset.prod_le_pow_card
        intro i hi
        obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
        exact hl k
      _ = _ := by rw [card]

/-- Only one-sided absolute continuity is needed on the finite joint quotients. -/
theorem singular_borel_8102 (h : ¬ ∃ k, MeasureTail E μ k) :
    ∃ ν : @Measure (Q E univ) (qBorel E univ), IsProbabilityMeasure ν ∧
      (∀ n : ℕ, @Measure.map _ _ (qBorel E univ) (qBorel E (Iio n)) (proj E n) ν ≪
        @Measure.map _ _ (qBorel E univ) (qBorel E (Iio n)) (proj E n) (qLaw E μ univ)) ∧
      ν ⟂ₘ qLaw E μ univ ∧ ¬ ν ≪ qLaw E μ univ := by
  obtain ⟨f,hf,A,hm,he,hp,hl,hu⟩ := select_blocks_8102 h
  let κ (i : ℕ) := cond (μ i) (A i)
  have prob (i) : IsProbabilityMeasure (κ i) := cond_isProbabilityMeasure (hp i)
  have _unchanged (i) (hi : i ∉ range f) : κ i = μ i := by
    simp only [κ,hu i hi,cond_univ]
  let R := univ.pi (fun i : (univ : Set ℕ) => A i.val)
  have inv : Inv E R := fun x y e hx i hi => he _ _ _ (q_eq.mp e i) (hx i hi)
  let S := q E '' R
  have eq : q E ⁻¹' S = R := pull_image inv
  have ms : MeasurableSet[qBorel E univ] S := by
    change MeasurableSet (q E ⁻¹' S)
    rw [eq]
    exact MeasurableSet.univ_pi fun i => hm i.val
  obtain ⟨one,zero⟩ := raw_box_8102 hf hm hp hl
  have h1 : qLaw E κ univ S = 1 := by
    rw [qLaw, Measure.map_apply (measurable_q E) ms, eq]
    exact one
  have h0 : qLaw E μ univ S = 0 := by
    rw [qLaw, Measure.map_apply (measurable_q E) ms, eq]
    exact zero
  refine ⟨qLaw E κ univ, qLaw_prob E κ univ, fun n => ?_, ?_, ?_⟩
  · rw [borel_marginal, borel_marginal]
    exact (finite_ac_8102 hm hp (Iio n)).map (measurable_q E)
  · exact Measure.MutuallySingular.symm ⟨S,ms,h0,by rw [prob_compl_eq_one_sub ms,h1,tsub_self]⟩
  · exact fun ac => one_ne_zero (h1.symm.trans (ac h0))

variable [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)] [∀ i, BorelSpace (X i)]

/-- Ordinary §8.10.2. The implication quantifies over every Borel quotient
probability. The head formula also applies to finite laws on the measurable quotient. -/
theorem printed_abs_continuous_finite_marginals_8_10_2 (b : CBE E) (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] :
    ((∃ h, MeasureTail E μ h) ↔
      ∀ ν : @Measure (Q E univ) (qBorel E univ), IsProbabilityMeasure ν →
        (∀ n : ℕ, @Measure.map _ _ (qBorel E univ) (qBorel E (Iio n)) (proj E n) ν ≪
          @Measure.map _ _ (qBorel E univ) (qBorel E (Iio n)) (proj E n) (qLaw E μ univ)) →
        ν ≪ qLaw E μ univ) ∧
    ∀ h, MeasureTail E μ h → BothHeadFormula E μ h := by
  refine ⟨⟨?_,?_⟩,fun _ er => positive_density b er⟩
  · rintro ⟨h,er⟩ ν hν ac
    exact ((positive_density b er).1 ν inferInstance).1.mp ac
  · intro all
    by_contra h
    obtain ⟨ν,p,a,_,bad⟩ := singular_borel_8102 h
    exact bad (all ν p a)

end FD
