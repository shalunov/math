module

public import PriceFieldGrid
public import CompactMoving
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! The compact fiber optimum is Borel; joint integer covers can be chosen
at any strictly positive accuracy. -/

public section
open scoped ENNReal BigOperators Classical Topology
open Set Filter MeasureTheory

namespace InvariantsUniversality.Transport.FiniteObservable

variable {T A B R : Type*} [MetricSpace A] [MetricSpace B]
  [CompactSpace A] [CompactSpace B]
  [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B] [Fintype R]

/-- Even non-nested grids have infimum equal to their original closed-level
primal optimum, provided their bracket radii vanish. -/
theorem compact_grid_iInf_is_primal (μ : Measure A) [IsProbabilityMeasure μ]
    (ν : Measure B) [IsProbabilityMeasure ν] (K : R → Set (A × B)) (hK : ∀ r, IsClosed (K r))
    (v : ℕ → ℝ) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hUp : ∀ n (σ : Measure (A × B)), σ.map Prod.fst = μ → σ.map Prod.snd = ν →
      (∑ j, σ.real (K j)) ≤ v n)
    (hLift : ∀ n, ∃ γ : Measure (A × B), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
      v n ≤ ∑ j, γ.real (Metric.thickening (r n) (K j))) :
    ∃ γ : Measure (A × B), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
      (∑ j, γ.real (K j)) = (⨅ n, v n) ∧
      ∀ σ : Measure (A × B), σ.map Prod.fst = μ → σ.map Prod.snd = ν →
        (∑ j, σ.real (K j)) ≤ (⨅ n, v n) := by
  choose γ hx hy hg using hLift
  have hγm (n : ℕ) : IsProbabilityMeasure ((γ n).map Prod.fst) := hx n ▸ inferInstance
  have hγp (n : ℕ) : IsProbabilityMeasure (γ n) :=
    Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable
  let P : ℕ → ProbabilityMeasure (A × B) := fun n => ⟨γ n, hγp n⟩
  have hPx (n : ℕ) : (P n).map Prod.fst = μ.toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (hx n)
  have hPy (n : ℕ) : (P n).map Prod.snd = ν.toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (hy n)
  obtain ⟨u, Q, hu, hlim, hQx, hQy⟩ :=
    exists_cofinal_probabilityCoupling_limit μ.toProbabilityMeasure ν.toProbabilityMeasure P hPx hPy
  have hx' : (Q : Measure (A × B)).map Prod.fst = μ :=
    congrArg (fun p : ProbabilityMeasure A => p.toMeasure) hQx
  have hy' : (Q : Measure (A × B)).map Prod.snd = ν :=
    congrArg (fun p : ProbabilityMeasure B => p.toMeasure) hQy
  have hbelow : BddBelow (range v) := ⟨_, fun _ ⟨n, hn⟩ => hn ▸ hUp n _ hx' hy'⟩
  have hal (σ : Measure (A × B)) (hsx : σ.map Prod.fst = μ) (hsy : σ.map Prod.snd = ν) :
      (∑ j, σ.real (K j)) ≤ ⨅ n, v n := le_ciInf fun n => hUp n σ hsx hsy
  refine ⟨Q, hx', hy', le_antisymm (hal Q hx' hy') ?_, hal⟩
  apply _root_.le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, hn⟩ := (eventually_sum_measureReal_thickening_le_of_tendsto hlim K hK
      (hr.mono_left hu) hε).exists
  exact (ciInf_le hbelow n).trans ((hg n).trans hn)

variable [MeasurableSpace T] [Nonempty A] [Nonempty B]

/-- Borel optimal value for an upper-measurable field of finite closed levels
with measurably varying probability marginals. Each fiber has a primal
maximizer; jointly Borel integer prices cover all pairs at any positive
accuracy. An exactly optimizing jointly Borel price selector is not asserted. -/
theorem exists_borel_compact_price_value_and_near_prices
    (μ : T → Measure A) (ν : T → Measure B)
    (hμp : ∀ t, IsProbabilityMeasure (μ t)) (hνp : ∀ t, IsProbabilityMeasure (ν t))
    (hμ : ∀ U : Set A, MeasurableSet U → Measurable (fun t => (μ t).real U))
    (hν : ∀ U : Set B, MeasurableSet U → Measurable (fun t => (ν t).real U))
    (K : T → R → Set (A × B)) (hclosed : ∀ t j, IsClosed (K t j))
    (hK : ∀ j U, IsOpen U → MeasurableSet {t | K t j ⊆ U}) :
    ∃ v : T → ℝ, Measurable v ∧
      (∀ t, ∃ γ : Measure (A × B), γ.map Prod.fst = μ t ∧ γ.map Prod.snd = ν t ∧
        (∑ j, γ.real (K t j)) = v t ∧
        ∀ σ : Measure (A × B), σ.map Prod.fst = μ t → σ.map Prod.snd = ν t →
          (∑ j, σ.real (K t j)) ≤ v t) ∧
      ∀ ε > (0 : ℝ), ∃ (f : T × A → ℤ) (g : T × B → ℤ), Measurable f ∧ Measurable g ∧
        (∀ t x, 0 ≤ f (t, x) ∧ f (t, x) ≤ (Fintype.card R : ℤ)) ∧
        (∀ t y, 0 ≤ g (t, y) ∧ g (t, y) ≤ (Fintype.card R : ℤ)) ∧
        (∀ t x y, (∑ j, if (x, y) ∈ K t j then (1 : ℤ) else 0) ≤ f (t, x) + g (t, y)) ∧
        ∀ t, (∫ x, (f (t, x) : ℝ) ∂μ t) + (∫ y, (g (t, y) : ℝ) ∂ν t) ≤ v t + ε := by
  let d : ℕ → ℝ := fun n => 1 / (n + 1)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hdlim : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hdl : Tendsto (fun n => d n + d n) atTop (𝓝 0) := by
    simpa only [add_zero] using hdlim.add hdlim
  choose f g p hf hg hp hfbd hgbd hcov hcost hUp hLift using
    fun n => exists_jointly_measurable_compact_grid_prices μ ν hμp hνp hμ hν K hK (d n) (hd n)
  let v : T → ℝ := fun t => ⨅ n, p n t
  have hv (t : T) : ∃ γ : Measure (A × B), γ.map Prod.fst = μ t ∧ γ.map Prod.snd = ν t ∧
        (∑ j, γ.real (K t j)) = v t ∧
        ∀ σ : Measure (A × B), σ.map Prod.fst = μ t → σ.map Prod.snd = ν t →
          (∑ j, σ.real (K t j)) ≤ v t := by
    have := hμp t
    have := hνp t
    exact compact_grid_iInf_is_primal (μ t) (ν t) (K t) (hclosed t)
      (fun n => p n t) _ hdl (fun n => hUp n t) (fun n => hLift n t)
  have hvm : Measurable v := Measurable.iInf hp
  refine ⟨v, hvm, hv, ?_⟩
  intro ε hε
  let P : T → ℕ → Prop := fun t n => p n t < v t + ε
  have hP (n : ℕ) : MeasurableSet {t | P t n} :=
    measurableSet_lt (hp n) (hvm.add_const ε)
  have hex (t : T) : ∃ n, P t n :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right (v t) hε)
  obtain ⟨k, hk, hkm⟩ := exists_measurable_catalog_choice P hP hex
  have hkm' : Measurable k := hkm id
  let F : T × A → ℤ := fun z => f (k z.1) z
  let G : T × B → ℤ := fun z => g (k z.1) z
  have hFm : Measurable (fun z : (T × A) × ℕ => f z.2 z.1) :=
    measurable_from_prod_countable_left hf
  have hGm : Measurable (fun z : (T × B) × ℕ => g z.2 z.1) :=
    measurable_from_prod_countable_left hg
  refine ⟨F, G, hFm.comp (measurable_id.prodMk (hkm'.comp measurable_fst)),
    hGm.comp (measurable_id.prodMk (hkm'.comp measurable_fst)),
    fun t => hfbd (k t) t, fun t => hgbd (k t) t, fun t => hcov (k t) t, ?_⟩
  intro t
  exact (hcost (k t) t).trans_le (hk t).le

end InvariantsUniversality.Transport.FiniteObservable

