module

public import HallOpenCore
import CompactAttainment
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Computing the two-sided optimum by the weighted open Hall cuts. -/

public section

open scoped ENNReal BigOperators Classical
open Set Filter MeasureTheory

namespace InvariantsUniversality.Transport.FiniteObservable

variable {X Y : Type*} {W : ℕ}

/-- A finite integer-valued integrable score has the exact layer-cake sum
against any finite measure, using its genuine successive superlevels. -/
theorem finite_nat_layer_integral {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] (p : S → ℕ) (E : Fin W → Set S)
    (hb : ∀ z, p z ≤ W) (hE : ∀ i, MeasurableSet (E i))
    (h : ∀ i z, z ∈ E i ↔ (i : ℕ) < p z) :
    Integrable (fun z => (p z : ℝ)) μ ∧
      (∫ z, (p z : ℝ) ∂μ) = ∑ i, μ.real (E i) := by
  let u : Fin W → S → ℝ := fun i => (E i).indicator (fun _ => 1)
  have hu (i : Fin W) : Integrable (u i) μ := (integrable_const 1).indicator (hE i)
  have heq : (fun z => (p z : ℝ)) = fun z => ∑ i, u i z := by
    funext z
    symm
    simp only [u, Set.indicator_apply, h, Finset.sum_boole,
      Fin.card_filter_val_lt, min_eq_right (hb z)]
  rw [heq]
  refine ⟨integrable_finsetSum _ (fun i _ => hu i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hu i)]
  exact Finset.sum_congr rfl fun i _ => integral_indicator_one (hE i)

variable [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y] [Nonempty X]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

/-- A real cost of a literal Hall chain; functions in the infimum are
required separately to be open and nested. -/
@[expose] noncomputable def hallChainCost (μ : Measure X) (ν : Measure Y)
    (K : Fin W → Set (X × Y)) (A : Fin W → Set X) : ℝ :=
  (∑ i, μ.real (A i)) + ∑ j, ν.real (hallRightLevel K A j)

omit [Nonempty X] in
/-- Outer regularity produces an open nested chain approximating the left
dual price, while still covering every point of each price superlevel. -/
theorem exists_open_hallChain_above (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : Fin W → Set X, (∀ i, IsOpen (A i)) ∧ Antitone A ∧
      (∀ (i : Fin W) x, (i : ℕ) < f x → x ∈ A i) ∧
      (∑ i, μ.real (A i)) ≤ (∑ i : Fin W, μ.real {x | (i : ℕ) < f x}) + ε := by
  let d : ℝ := ε / (W + 1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hstage (i : Fin W) : ∃ O : Set X, {x | (i : ℕ) < f x} ⊆ O ∧ IsOpen O ∧
      μ.real O ≤ μ.real {x | (i : ℕ) < f x} + d := by
    have hpos : ENNReal.ofReal d ≠ 0 := (ENNReal.ofReal_pos.mpr hd).ne'
    obtain ⟨O, hs, ho, hm⟩ :=
      Set.exists_isOpen_lt_add (μ := μ) {x | (i : ℕ) < f x}
        (measure_ne_top _ _) hpos
    have ht : μ {x | (i : ℕ) < f x} + ENNReal.ofReal d ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩
    have hto := ENNReal.toReal_mono ht hm.le
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hd.le] at hto
    exact ⟨O, hs, ho, hto⟩
  choose O hOsub hOop hOcost using hstage
  let A : Fin W → Set X := fun i => ⋂ j : {j : Fin W // j ≤ i}, O j
  have hOp (i : Fin W) : IsOpen (A i) := isOpen_iInter_of_finite fun j => hOop j
  have hsub (i : Fin W) : A i ⊆ O i := iInter_subset (fun j : {j : Fin W // j ≤ i} => O j) ⟨i, le_rfl⟩
  refine ⟨A,hOp,?_,?_,?_⟩
  · intro i j hij x hx
    refine mem_iInter.mpr fun k => ?_
    exact mem_iInter.mp hx ⟨k, k.property.trans hij⟩
  · intro i x hx
    refine mem_iInter.mpr fun j => hOsub j ?_
    exact (show (j.val : ℕ) ≤ (i : ℕ) from j.property).trans_lt hx
  · calc
      _ ≤ ∑ i : Fin W, (μ.real {x | (i : ℕ) < f x} + d) :=
        Finset.sum_le_sum fun i _ => (measureReal_mono (hsub i)).trans (hOcost i)
      _ = (∑ i : Fin W, μ.real {x | (i : ℕ) < f x}) + (W : ℝ) * d := by
        rw [Finset.sum_add_distrib]
        simp
      _ ≤ _ := by
        gcongr
        dsimp [d]
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (W : ℝ)+1)]
        nlinarith

/-- The weighted Hall open-chain infimum from one optimal integer pair
and one equal-valued exact-marginal coupling. This theorem fills the
right-price elimination step in Edition VII `geo:hall-t:cuts`. -/
theorem weighted_hall_open_cut_isGLB_of_certificate (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (w : X × Y → ℕ) (K : Fin W → Set (X × Y)) (hw : ∀ z, w z ≤ W)
    (hK : ∀ i, IsClosed (K i)) (hlevel : ∀ i z, z ∈ K i ↔ (i : ℕ) < w z)
    (v : ℝ) (f : X → ℕ) (g : Y → ℕ) (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ x, f x ≤ W) (hgb : ∀ y, g y ≤ W)
    (hcov : ∀ x y, w (x,y) ≤ f x + g y)
    (hc : (∫ x, (f x : ℝ) ∂μ) + (∫ y, (g y : ℝ) ∂ν) = v)
    (γ : Measure (X × Y)) (hx : γ.map Prod.fst = μ) (hy : γ.map Prod.snd = ν)
    (hγ : (∑ i, γ.real (K i)) = v) :
    IsGLB {c : ℝ | ∃ A : Fin W → Set X, (∀ i, IsOpen (A i)) ∧ Antitone A ∧
      hallChainCost μ ν K A = c} v := by
  have : IsFiniteMeasure γ := isFiniteMeasure_of_map_fst hx
  have hℓ (A : Fin W → Set X) (ho : ∀ i, IsOpen (A i)) (hA : Antitone A) :=
    finite_nat_layer_integral μ (hallRowPrice A) A (hallRowPrice_le A)
      (fun i => (ho i).measurableSet) (fun i x => mem_hallChain_iff A hA x i)
  have hr (A : Fin W → Set X) (ho : ∀ i, IsOpen (A i)) (hA : Antitone A) :=
    finite_nat_layer_integral ν (hallRightPrice w A) (hallRightLevel K A)
      (hallRightPrice_le w A hw)
      (fun j => (isCompact_hallRightLevel K A hK ho j).isClosed.measurableSet)
      (mem_hallRightLevel_iff w K A hw hA hlevel)
  have hfin := finite_nat_layer_integral γ w K hw (fun i => (hK i).measurableSet) hlevel
  have hfg := finite_nat_layer_integral μ f (fun i : Fin W => {x | (i : ℕ) < f x}) hfb
    (fun i => measurableSet_lt measurable_const hf) (fun _ _ => Iff.rfl)
  have hgg := finite_nat_layer_integral ν g (fun i : Fin W => {y | (i : ℕ) < g y}) hgb
    (fun i => measurableSet_lt measurable_const hg) (fun _ _ => Iff.rfl)
  refine ⟨?_,?_⟩
  · rintro _ ⟨A, ho, hA, rfl⟩
    rw [hallChainCost, ← (hℓ A ho hA).2, ← (hr A ho hA).2, ← hγ, ← hfin.2]
    have hLX : Integrable (fun x => (hallRowPrice A x : ℝ)) (γ.map Prod.fst) :=
      hx ▸ (hℓ A ho hA).1
    have hRY : Integrable (fun y => (hallRightPrice w A y : ℝ)) (γ.map Prod.snd) :=
      hy ▸ (hr A ho hA).1
    have hL := hLX.comp_measurable measurable_fst
    have hR := hRY.comp_measurable measurable_snd
    change Integrable (fun z : X × Y => (hallRowPrice A z.1 : ℝ)) γ at hL
    change Integrable (fun z : X × Y => (hallRightPrice w A z.2 : ℝ)) γ at hR
    rw [← hx, ← hy, integral_map measurable_fst.aemeasurable hLX.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable hRY.aestronglyMeasurable,
      ← integral_add hL hR]
    apply integral_mono hfin.1 (hL.add hR)
    rintro ⟨x,y⟩
    change (w (x,y) : ℝ) ≤ (hallRowPrice A x : ℝ) + (hallRightPrice w A y : ℝ)
    simpa only [Nat.cast_add] using (Nat.cast_le (α := ℝ)).2 (hallRightPrice_cover w A hw x y)
  · intro b hb
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨A,ho,hA,hAsub,hcost⟩ := exists_open_hallChain_above (W := W) μ f ε hε
    have hfA (x : X) : f x ≤ hallRowPrice A x := by
      by_contra nh
      have hlt : hallRowPrice A x < f x := Nat.lt_of_not_ge nh
      let i : Fin W := ⟨hallRowPrice A x, hlt.trans_le (hfb x)⟩
      exact (Nat.lt_irrefl _) ((mem_hallChain_iff A hA x i).1 (hAsub i x hlt))
    have hgA (y : Y) : hallRightPrice w A y ≤ g y :=
      hallRightPrice_le_of_cover w A g (fun x y => (hcov x y).trans (Nat.add_le_add_right (hfA x) _)) y
    have hr_le : (∫ y, (hallRightPrice w A y : ℝ) ∂ν) ≤ ∫ y, (g y : ℝ) ∂ν :=
      integral_mono (hr A ho hA).1 hgg.1 (fun y => (Nat.cast_le (α := ℝ)).2 (hgA y))
    calc
      b ≤ hallChainCost μ ν K A := hb ⟨A,ho,hA,rfl⟩
      _ ≤ v + ε := by
        rw [hallChainCost, ← (hr A ho hA).2, ← hc]
        rw [← hfg.2] at hcost
        linarith

end InvariantsUniversality.Transport.FiniteObservable

