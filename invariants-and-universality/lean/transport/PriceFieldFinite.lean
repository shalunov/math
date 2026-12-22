module

public import SupportedWeighted
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Group.Arithmetic

/-! Jointly measurable integer prices for a varying finite transport problem. -/

public section
open scoped BigOperators Classical
open Set MeasureTheory
open InvariantsUniversality.Transport.ThresholdRounding
open InvariantsUniversality.Transport.FiniteWeighted

namespace InvariantsUniversality.Transport.FiniteObservable

/-- Select the first acceptable member of any fixed countable catalog. The
predicate can genuinely depend on the measurable parameter. -/
theorem exists_measurable_catalog_choice {T C : Type*} [MeasurableSpace T]
    [Countable C] [Nonempty C] (P : T → C → Prop)
    (hP : ∀ c, MeasurableSet {t | P t c}) (hne : ∀ t, ∃ c, P t c) :
    ∃ k : T → C, (∀ t, P t (k t)) ∧
      ∀ {D : Type*} [MeasurableSpace D] (g : C → D), Measurable (g ∘ k) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat C
  have hex (t : T) : ∃ i : ℕ, P t (e i) := by
    obtain ⟨c, hc⟩ := hne t
    obtain ⟨i, rfl⟩ := he c
    exact ⟨i, hc⟩
  have hm : Measurable (fun t => Nat.find (hex t)) :=
    measurable_find hex (fun i => hP (e i))
  refine ⟨fun t => e (Nat.find (hex t)), fun t => Nat.find_spec (hex t), ?_⟩
  intro D _ g
  exact (measurable_of_countable (g ∘ e)).comp hm

variable {T I J : Type*} [MeasurableSpace T] [Fintype I] [Fintype J]

/-- Weak duality for a finite support with a cover required only on its
allowed cells. -/
theorem supported_subscore_le_price (a : I → ℝ) (b : J → ℝ)
    (E : I → J → Prop) (w : I → J → ℤ) (p : I × J → ℝ)
    (hp : FiniteHall.IsSubplan a b E (fun i j => p (i, j)))
    (F : I → ℝ) (G : J → ℝ) (hf : ∀ i, 0 ≤ F i) (hg : ∀ j, 0 ≤ G j)
    (hcover : ∀ i j, E i j → (w i j : ℝ) ≤ F i + G j) :
    score w p ≤ priceCost a b F G := by
  let u : I → J → ℤ := fun i j => if E i j then w i j else 0
  have hEq : score w p = score u p := by
    unfold score
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : E i j <;> simp [u, h, hp.off i j]
  rw [hEq]
  apply subscore_le_price (p := p) ⟨hp.nonneg, fun _ _ h => (h trivial).elim, hp.row_le, hp.col_le⟩
    hf hg
  intro i j
  by_cases h : E i j
  · simpa only [u, ite_eq_left h] using hcover i j h
  · simpa only [u, ite_eq_right h, Int.cast_zero] using add_nonneg (hf i) (hg j)

omit [MeasurableSpace T] in
private theorem measurable_cost_fixed_prices {S : Type*} [MeasurableSpace S]
    (a : S → I → ℝ) (b : S → J → ℝ) (ha : ∀ i, Measurable (fun s => a s i))
    (hb : ∀ j, Measurable (fun s => b s j)) (F : I → ℝ) (G : J → ℝ) :
    Measurable (fun s => priceCost (a s) (b s) F G) := by
  change Measurable (fun s => (∑ i, a s i * F i) + (∑ j, b s j * G j))
  exact (Finset.measurable_sum _ fun i _ => (ha i).mul_const (F i)).add
    (Finset.measurable_sum _ fun j _ => (hb j).mul_const (G j))

/-- One jointly measurable optimal price pair for a finite table whose
budgets, allowed support and integer rewards all may vary. Finite-label
joint measurability is expressed on the actual products with the parameter. -/
theorem exists_jointly_measurable_finite_prices
    [MeasurableSpace I] [MeasurableSpace J] [MeasurableSingletonClass I] [MeasurableSingletonClass J]
    (a : T → I → ℝ) (b : T → J → ℝ) (E : T → I → J → Prop) (w : T → I → J → ℤ) (W : ℕ)
    (ha : ∀ i, Measurable (fun t => a t i)) (hb : ∀ j, Measurable (fun t => b t j))
    (hE : ∀ i j, MeasurableSet {t | E t i j}) (hw : ∀ i j, Measurable (fun t => w t i j))
    (ha0 : ∀ t i, 0 ≤ a t i) (hb0 : ∀ t j, 0 ≤ b t j)
    (hwbd : ∀ t i j, E t i j → 0 ≤ w t i j ∧ w t i j ≤ (W : ℤ)) :
    ∃ (f : T × I → ℤ) (g : T × J → ℤ) (v : T → ℝ),
      Measurable f ∧ Measurable g ∧ Measurable v ∧
      (∀ t i, 0 ≤ f (t, i) ∧ f (t, i) ≤ (W : ℤ)) ∧
      (∀ t j, 0 ≤ g (t, j) ∧ g (t, j) ≤ (W : ℤ)) ∧
      (∀ t i j, E t i j → w t i j ≤ f (t, i) + g (t, j)) ∧
      (∀ t, priceCost (a t) (b t) (fun i => (f (t, i) : ℝ)) (fun j => (g (t, j) : ℝ)) = v t) ∧
      (∀ t, ∃ p : I × J → ℝ,
        FiniteHall.IsSubplan (a t) (b t) (E t) (fun i j => p (i, j)) ∧
        score (w t) p = v t ∧
        ∀ q : I × J → ℝ, FiniteHall.IsSubplan (a t) (b t) (E t) (fun i j => q (i, j)) →
          score (w t) q ≤ v t) := by
  classical
  let C := (I → Fin (W + 1)) × (J → Fin (W + 1))
  let left : C → I → ℤ := fun c i => (c.1 i).val
  let right : C → J → ℤ := fun c j => (c.2 j).val
  have hleft (c : C) (i : I) : 0 ≤ left c i ∧ left c i ≤ (W : ℤ) := by
    exact ⟨Int.natCast_nonneg _, by
      change ((c.1 i).val : ℤ) ≤ (W : ℤ)
      exact_mod_cast Nat.le_of_lt_succ (c.1 i).isLt⟩
  have hright (c : C) (j : J) : 0 ≤ right c j ∧ right c j ≤ (W : ℤ) := by
    exact ⟨Int.natCast_nonneg _, by
      change ((c.2 j).val : ℤ) ≤ (W : ℤ)
      exact_mod_cast Nat.le_of_lt_succ (c.2 j).isLt⟩
  let legal : T → C → Prop := fun t c => ∀ i j, E t i j → w t i j ≤ left c i + right c j
  let cost : T → C → ℝ := fun t c => priceCost (a t) (b t)
    (fun i => (left c i : ℝ)) (fun j => (right c j : ℝ))
  let best : T → C → Prop := fun t c =>
    legal t c ∧ ∀ d, legal t d → cost t c ≤ cost t d
  have hCm : ∀ c : C, Measurable (fun t => cost t c) := fun c =>
    measurable_cost_fixed_prices a b ha hb _ _
  have hLm (c : C) : MeasurableSet {t | legal t c} := by
    change MeasurableSet {t | ∀ i j, E t i j → w t i j ≤ left c i + right c j}
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    exact (hE i j).himp (measurableSet_le (hw i j) measurable_const)
  have hBm (c : C) : MeasurableSet {t | best t c} := by
    change MeasurableSet {t | legal t c ∧ ∀ d, legal t d → cost t c ≤ cost t d}
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (hLm c).inter (MeasurableSet.iInter fun d => ?_)
    exact (hLm d).himp (measurableSet_le (hCm c) (hCm d))
  have hweak (t : T) (c : C) (hc : legal t c) (p : I × J → ℝ)
      (hp : FiniteHall.IsSubplan (a t) (b t) (E t) (fun i j => p (i, j))) :
      score (w t) p ≤ cost t c := by
    refine supported_subscore_le_price _ _ _ _ _ hp _ _
      (fun i => by exact_mod_cast (hleft c i).1)
      (fun j => by exact_mod_cast (hright c j).1) (fun i j hij => ?_)
    exact_mod_cast hc i j hij
  have hne (t : T) : ∃ c, best t c := by
    obtain ⟨p, f, g, hp, _, hf, hg, hcov, hcost⟩ :=
      exists_weighted_supported_optimum (a t) (b t) (E t) (w t) W
        (ha0 t) (hb0 t) (hwbd t)
    let c : C := (fun i => ⟨(f i).toNat, Nat.lt_succ_of_le
      (Int.toNat_le.mpr ((hf i).2))⟩, fun j => ⟨(g j).toNat, Nat.lt_succ_of_le
      (Int.toNat_le.mpr ((hg j).2))⟩)
    have hf' (i : I) : left c i = f i := Int.toNat_of_nonneg (hf i).1
    have hg' (j : J) : right c j = g j := Int.toNat_of_nonneg (hg j).1
    have hc : legal t c := fun i j h => by simpa only [hf', hg'] using hcov i j h
    have hc' : cost t c = score (w t) p := by simpa only [cost, hf', hg'] using hcost
    exact ⟨c, hc, fun d hd => hc'.trans_le (hweak t d hd p hp)⟩
  have : Nonempty C := ⟨fun _ => 0, fun _ => 0⟩
  obtain ⟨k, hk, hkm⟩ := exists_measurable_catalog_choice best hBm hne
  let f : T × I → ℤ := fun z => left (k z.1) z.2
  let g : T × J → ℤ := fun z => right (k z.1) z.2
  let v : T → ℝ := fun t => cost t (k t)
  have hfcoord (i : I) : Measurable (fun t => f (t, i)) := hkm (fun c => left c i)
  have hgcoord (j : J) : Measurable (fun t => g (t, j)) := hkm (fun c => right c j)
  have hf : Measurable f := measurable_from_prod_countable_left hfcoord
  have hg : Measurable g := measurable_from_prod_countable_left hgcoord
  have hcoe := measurable_of_countable (fun m : ℤ => (m : ℝ))
  have hv : Measurable v := (Finset.measurable_sum _ fun i _ => (ha i).mul (hcoe.comp (hfcoord i))).add
    (Finset.measurable_sum _ fun j _ => (hb j).mul (hcoe.comp (hgcoord j)))
  refine ⟨f, g, v, hf, hg, hv, fun t => hleft (k t), fun t => hright (k t),
    fun t => (hk t).1, fun _ => rfl, ?_⟩
  intro t
  obtain ⟨p, F, G, hp, hmax, hF, hG, hcov, hcost⟩ :=
    exists_weighted_supported_optimum (a t) (b t) (E t) (w t) W
      (ha0 t) (hb0 t) (hwbd t)
  let d : C := (fun i => ⟨(F i).toNat, Nat.lt_succ_of_le (Int.toNat_le.mpr ((hF i).2))⟩,
    fun j => ⟨(G j).toNat, Nat.lt_succ_of_le (Int.toNat_le.mpr ((hG j).2))⟩)
  have hF' (i : I) : left d i = F i := Int.toNat_of_nonneg (hF i).1
  have hG' (j : J) : right d j = G j := Int.toNat_of_nonneg (hG j).1
  have hd : legal t d := fun i j h => by simpa only [hF', hG'] using hcov i j h
  have hd' : cost t d = score (w t) p := by simpa only [cost, hF', hG'] using hcost
  have hval : score (w t) p = v t := le_antisymm (hweak t (k t) (hk t).1 p hp)
    (((hk t).2 d hd).trans_eq hd')
  exact ⟨p, hp, hval, fun q hq => (hmax q hq).trans_eq hval⟩

end InvariantsUniversality.Transport.FiniteObservable

