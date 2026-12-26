import IU923Measure

/-! The horizontal finite-stage test under the fair array law.
The first n coordinates in pairing order are independent fair bits. We
count each passing string once regardless of its number of bounded witnesses. -/

open Set MeasureTheory ProbabilityTheory InvariantsUniversality.RowPermutation
open scoped ENNReal

namespace IU923

abbrev BitString (n : ℕ) := Fin n → Bool

def readString (n : ℕ) (x : W) : BitString n :=
  fun j => x (Nat.unpair j).1 (Nat.unpair j).2

theorem measurable_readString (n : ℕ) : Measurable (readString n) :=
  .of_eval fun j => (continuous_apply_apply (Nat.unpair j).1 (Nat.unpair j).2).measurable

noncomputable abbrev fairBit : Measure Bool :=
  bernoulliMeasure true false ⟨1/2, by constructor <;> norm_num⟩

theorem fairBit_singleton (b : Bool) : fairBit {b} = (2 : ℝ≥0∞)⁻¹ := by
  unfold fairBit
  rw [bernoulliMeasure_apply _ (measurableSet_singleton b)]
  cases b <;> norm_num [unitInterval.toNNReal, unitInterval.symm]
  all_goals
    apply (ENNReal.ofReal_coe_nnreal (p := ⟨1/2, by norm_num⟩)).symm.trans
    change ENNReal.ofReal (1 / 2) = _
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num

/-- Flatten the genuine product of row laws, then restrict to distinct
pair coordinates. In particular, the pairs may come from the same row. -/
theorem readString_law (n : ℕ) :
    μ.map (readString n) = Measure.pi (fun _ : Fin n => fairBit) := by
  let e := (MeasurableEquiv.curry ℕ ℕ Bool).symm
  let u : Fin n → ℕ × ℕ := fun j => Nat.unpair j
  have hu : Function.Injective u := by
    intro j k h
    exact Fin.ext (Nat.pairEquiv.symm.injective h)
  let r : (ℕ × ℕ → Bool) → BitString n := fun z j => z (u j)
  have hr : Measurable r := .of_eval fun _ => measurable_pi_apply _
  have hμ : μ.map e = Measure.infinitePi (fun _ : ℕ × ℕ => fairBit) :=
    Measure.infinitePi_map_curry_symm (fun _ _ : ℕ => fairBit)
  change μ.map (r ∘ e) = _
  rw [← Measure.map_map hr e.measurable, hμ, ← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ × ℕ => fairBit) hu

theorem readString_mass {n : ℕ} (s : Finset (BitString n)) :
    μ (readString n ⁻¹' (s : Set (BitString n))) = (s.card : ℝ≥0∞) / 2 ^ n := by
  have hd : (s : Set (BitString n)).PairwiseDisjoint (fun a => ({a} : Set (BitString n))) :=
    fun _ _ _ _ h => Set.disjoint_singleton.mpr h
  have hs : (s : Set (BitString n)) = ⋃ a ∈ s, {a} := by
    ext a
    simp
  rw [← Measure.map_apply (measurable_readString n) s.measurableSet, readString_law,
    hs, measure_biUnion_finset hd
      (fun a _ => measurableSet_singleton a)]
  simp [Measure.pi_singleton, fairBit_singleton, nsmul_eq_mul, ENNReal.div_eq_inv_mul,
    ENNReal.inv_pow, mul_comm]

/-- Only the first n entries will be queried at stage n. -/
def bitInput {n : ℕ} (u : BitString n) (y : B) : B :=
  fun j => Nat.pair (if hj : j < n then (u ⟨j, hj⟩).toNat else 0) (y j)

theorem pre_bitInput (x : W) (y : B) {k n : ℕ} (hk : k ≤ n) :
    pre (bitInput (readString n x) y) k = pre (cp (x, y)) k := by
  unfold pre
  refine congrArg Encodable.encode (congrArg List.ofFn (funext fun j => ?_))
  simp only [bitInput, readString, cp, dite_eq_left (j.isLt.trans_le hk)]

/-- The set of passing Boolean strings is computable by a finite search
over the bounded witness strings and the initial test lengths. -/
def goodStrings (t : PR) (y b : B) (n : ℕ) : Finset (BitString n) :=
  Finset.univ.filter fun u => ∃ v : BoundString b n, ∀ k : Fin (n+1),
    run t (Nat.pair (pre (bitInput u y) k) (pre (pad v) k)) = 0

theorem stage_readString (t : PR) (y b : B) (n : ℕ) :
    stage t (fun x : W => cp (x, y)) b n =
      readString n ⁻¹' (goodStrings t y b n : Set (BitString n)) := by
  ext x
  simp only [stage, Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, goodStrings,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact exists_congr fun _ => forall_congr' fun k => by
    rw [pre_bitInput x y (Nat.le_of_lt_succ k.isLt)]

theorem fair_stage_mass (t : PR) (y b : B) (n : ℕ) :
    μ (stage t (fun x : W => cp (x, y)) b n) = ((goodStrings t y b n).card : ℝ≥0∞) / 2 ^ n := by
  rw [stage_readString, readString_mass]

theorem lt_fair_stage_iff (t : PR) (y b : B) (n a d : ℕ) :
    (a : ℝ≥0∞) / ((d : ℝ≥0∞) + 1) < μ (stage t (fun x : W => cp (x, y)) b n) ↔
      a * 2 ^ n < (goodStrings t y b n).card * (d + 1) := by
  rw [fair_stage_mass, ENNReal.div_lt_iff (Or.inl (by positivity)) (Or.inr (by simp)),
    ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul,
    ENNReal.lt_div_iff_mul_lt (Or.inl (by positivity)) (Or.inl (by finiteness))]
  exact_mod_cast Iff.rfl

end IU923
