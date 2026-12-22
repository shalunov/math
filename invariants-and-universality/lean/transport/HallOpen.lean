module

public import HallOpenValue
import CompactAttainment

/-! Edition VII's weighted Hall cuts, derived from the full exact price field. -/

public section

open scoped BigOperators Classical
open Set MeasureTheory

namespace InvariantsUniversality.Transport.FiniteObservable

variable {T X Y : Type*} [MeasurableSpace T] [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

/-- Edition VII `geo:hall-t:cuts`: for compact levels and varying
probability budgets, the expected score has a primal maximum, an exact
jointly Borel minimum integer price, and the same greatest lower bound
over precisely the printed costs of nested open row chains. No optimal
coupling is selected jointly in the parameter. -/
theorem exists_borel_weighted_hall_cuts
    (μ : T → Measure X) (ν : T → Measure Y)
    (hμp : ∀ t, IsProbabilityMeasure (μ t)) (hνp : ∀ t, IsProbabilityMeasure (ν t))
    (hμ : ∀ U : Set X, MeasurableSet U → Measurable (fun t => (μ t).real U))
    (hν : ∀ U : Set Y, MeasurableSet U → Measurable (fun t => (ν t).real U))
    (W : ℕ) (w : T → X × Y → ℕ) (hw : ∀ t z, w t z ≤ W)
    (K : T → Fin W → Set (X × Y)) (hcl : ∀ t j, IsClosed (K t j))
    (hK : ∀ j U, IsOpen U → MeasurableSet {t | K t j ⊆ U})
    (hlevel : ∀ t j z, z ∈ K t j ↔ (j : ℕ) < w t z) :
    ∃ (v : T → ℝ) (f : T × X → ℕ) (g : T × Y → ℕ),
      Measurable v ∧ Measurable f ∧ Measurable g ∧
      (∀ t x, f (t,x) ≤ W) ∧ (∀ t y, g (t,y) ≤ W) ∧
      (∀ t x y, w t (x,y) ≤ f (t,x) + g (t,y)) ∧
      (∀ t, (∫ x, (f (t,x) : ℝ) ∂μ t) + (∫ y, (g (t,y) : ℝ) ∂ν t) = v t) ∧
      ∀ t,
        (∃ γ : Measure (X × Y), γ.map Prod.fst = μ t ∧ γ.map Prod.snd = ν t ∧
          (∫ z, (w t z : ℝ) ∂γ) = v t ∧
          ∀ σ : Measure (X × Y), σ.map Prod.fst = μ t → σ.map Prod.snd = ν t →
            (∫ z, (w t z : ℝ) ∂σ) ≤ v t) ∧
        IsGLB {c : ℝ | ∃ A : Fin W → Set X, (∀ i, IsOpen (A i)) ∧ Antitone A ∧
          hallChainCost (μ t) (ν t) (K t) A = c} (v t) ∧
        ∀ (u : X → ℝ) (z : Y → ℝ), Integrable u (μ t) → Integrable z (ν t) →
          (∀ x y, (w t (x,y) : ℝ) ≤ u x + z y) →
          v t ≤ (∫ x, u x ∂μ t) + (∫ y, z y ∂ν t) := by
  classical
  let wZ : T → X × Y → ℤ := fun t z => w t z
  have hW (t : T) (z : X × Y) : 0 ≤ wZ t z ∧ wZ t z ≤ (W : ℤ) :=
    ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (hw t z)⟩
  have hlevelZ (t : T) (i : Fin W) :
      (⋃ _ : ℕ, K t i) = {z | ((i : ℕ) : ℤ) < wZ t z} := by
    rw [Set.iUnion_const]
    ext z
    exact (hlevel t i z).trans Int.ofNat_lt.symm
  obtain ⟨v,f₀,g₀,hv,hf₀,hg₀,hf₀b,hg₀b,hc₀,hcost₀,hLub⟩ :=
    exists_borel_compact_superlevel_optimal_integer_prices μ ν hμp hνp hμ hν
      W wZ hW (fun _ => K) (fun _ => hcl) (fun _ => hK) (fun _ _ => monotone_const) hlevelZ
  let f : T × X → ℕ := fun z => (f₀ z).toNat
  let g : T × Y → ℕ := fun z => (g₀ z).toNat
  have hf : Measurable f := (measurable_of_countable Int.toNat).comp hf₀
  have hg : Measurable g := (measurable_of_countable Int.toNat).comp hg₀
  have hfco (t : T) (x : X) : ((f (t,x) : ℕ) : ℤ) = f₀ (t,x) :=
    Int.toNat_of_nonneg (hf₀b t x).1
  have hgco (t : T) (y : Y) : ((g (t,y) : ℕ) : ℤ) = g₀ (t,y) :=
    Int.toNat_of_nonneg (hg₀b t y).1
  have hfb (t : T) (x : X) : f (t,x) ≤ W := Int.ofNat_le.1 ((hfco t x).trans_le (hf₀b t x).2)
  have hgb (t : T) (y : Y) : g (t,y) ≤ W := Int.ofNat_le.1 ((hgco t y).trans_le (hg₀b t y).2)
  have hc (t : T) (x : X) (y : Y) : w t (x,y) ≤ f (t,x) + g (t,y) := by
    apply Int.ofNat_le.1
    rw [Int.natCast_add, hfco, hgco]
    exact hc₀ t x y
  have hcost (t : T) : (∫ x, (f (t,x) : ℝ) ∂μ t) + (∫ y, (g (t,y) : ℝ) ∂ν t) = v t := by
    have hx (x : X) : (f (t,x) : ℝ) = (f₀ (t,x) : ℝ) := by
      have H := congrArg (fun z : ℤ => (z : ℝ)) (hfco t x)
      simpa only [Int.cast_natCast] using H
    have hy (y : Y) : (g (t,y) : ℝ) = (g₀ (t,y) : ℝ) := by
      have H := congrArg (fun z : ℤ => (z : ℝ)) (hgco t y)
      simpa only [Int.cast_natCast] using H
    simp_rw [hx, hy]
    exact hcost₀ t
  refine ⟨v,f,g,hv,hf,hg,hfb,hgb,hc,hcost,fun t => ?_⟩
  have := hμp t
  have := hνp t
  obtain ⟨γ,hx,hy,hmax,_⟩ := exists_compact_closed_level_max_isGLB (μ t) (ν t) (K t) (hcl t)
  have hσ (σ : Measure (X × Y)) (hxσ : σ.map Prod.fst = μ t) :
      (∫ z, (w t z : ℝ) ∂σ) = ∑ i, σ.real (K t i) := by
    have : IsFiniteMeasure σ := isFiniteMeasure_of_map_fst hxσ
    exact (finite_nat_layer_integral σ (w t) (K t) (hw t)
      (fun i => (hcl t i).measurableSet) (hlevel t)).2
  have hσZ (σ : Measure (X × Y)) (hxσ : σ.map Prod.fst = μ t) :
      (∫ z, (wZ t z : ℝ) ∂σ) = ∑ i, σ.real (K t i) := by
    simpa only [wZ, Int.cast_natCast] using hσ σ hxσ
  have hγv : (∑ i, γ.real (K t i)) = v t := by
    refine le_antisymm ((hLub t).1 ⟨γ, hx, hy, hσZ γ hx⟩) ((hLub t).2 ?_)
    rintro _ ⟨σ,hxs,hys,rfl⟩
    rw [hσZ σ hxs]
    exact hmax σ hxs hys
  refine ⟨⟨γ,hx,hy,(hσ γ hx).trans hγv,?_⟩, ?_,?_⟩
  · intro σ hxs hys
    rw [hσ σ hxs, ← hγv]
    exact hmax σ hxs hys
  · exact weighted_hall_open_cut_isGLB_of_certificate (μ t) (ν t) (w t) (K t)
      (hw t) (hcl t) (hlevel t) (v t) (fun x => f (t,x)) (fun y => g (t,y))
      (hf.comp measurable_prodMk_left) (hg.comp measurable_prodMk_left)
      (hfb t) (hgb t) (hc t) (hcost t) γ hx hy hγv
  · intro u z hu hz hcover
    have : IsFiniteMeasure γ := isFiniteMeasure_of_map_fst hx
    rw [← hγv]
    exact closedLevel_weak_dual (μ t) (ν t) γ hx hy (K t) (fun j => (hcl t j).measurableSet)
      hu hz (fun x y => by
        have hEq : (∑ j : Fin W, if (x,y) ∈ K t j then (1 : ℝ) else 0) = (w t (x,y) : ℝ) := by
          simp only [hlevel, Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right (hw t (x,y))]
        rw [hEq]
        exact hcover x y)

end InvariantsUniversality.Transport.FiniteObservable

