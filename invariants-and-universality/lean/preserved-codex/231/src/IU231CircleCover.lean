import IU231CircleCoverUniform
import Mathlib.Probability.ProductMeasure

/-! The finite cover in §2.3.1, Least-Supports.tex lines 623–631.
All m translated sets use the very same sequence of independent uniforms.
Each translated sample has the stipulated product law. -/

open Set Function Filter MeasureTheory
open InvariantsUniversality.PrimeExtension
open scoped Classical ENNReal
namespace InvariantsUniversality.Resampling
noncomputable section

def circleSample (a : Set ℕ) (ν : ℕ → Measure Bool) {m : ℕ} (j : Fin m)
    (u : ℕ → ℝ) : Cantor := fun n => circleBit a ν (j.val / (m : ℝ)) n (u n)

theorem circleSample_preserves (a : Set ℕ) (ν : ℕ → Measure Bool)
    [∀ n, IsProbabilityMeasure (ν n)] (hoff : ∀ n ∉ a, ν n {true} = 0)
    {m : ℕ} (j : Fin m) :
    MeasurePreserving (circleSample a ν j) (Measure.infinitePi (fun _ : ℕ => circleUniform))
      (Measure.infinitePi ν) := by
  let t := j.val / (m : ℝ)
  have pos : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_le j.val).trans_lt j.isLt
  have ht : t ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) pos.le,(div_lt_one pos).mpr (by exact_mod_cast j.isLt)⟩
  have eq : (fun n => circleUniform.map (circleBit a ν t n)) = ν :=
    funext (circleBit_law a ν hoff ht)
  refine ⟨measurable_pi_iff.mpr fun n =>
    (circleBit_measurable a ν t n).comp (measurable_pi_apply n),?_⟩
  exact (Measure.infinitePi_map_pi (fun _ : ℕ => circleUniform) (f := circleBit a ν t)
    (circleBit_measurable a ν t)).trans (congrArg Measure.infinitePi eq)

/-- If k is the cell containing the representative u, translate by
the residue of -k modulo m. The resulting point lies in the first cell. -/
theorem circle_grid_hit {m : ℕ} (hm : 0 < m) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    ∃ j : Fin m, circleShift (j.val / (m : ℝ)) u < 1 / (m : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let k : ℕ := ⌊u * m⌋₊
  have hk : (k : ℝ) ≤ u * m := Nat.floor_le (mul_nonneg hu.1 hm'.le)
  have ht : u * m < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk' : (k : ℝ) / m ≤ u := (div_le_iff₀ hm').mpr hk
  have ht' : u < (k : ℝ) / m + 1 / (m : ℝ) := by
    rw [← add_div]
    exact (lt_div_iff₀ hm').mpr ht
  by_cases z : k = 0
  · refine ⟨⟨0,hm⟩,?_⟩
    simpa [circleShift,hu.2,z] using ht'
  · have hkm : k < m := by
      have : (k : ℝ) < m := hk.trans_lt (by simpa using mul_lt_mul_of_pos_right hu.2 hm')
      exact_mod_cast this
    let j : Fin m := ⟨m-k,by omega⟩
    have eq : (j.val : ℝ) / m = 1 - (k : ℝ) / m := by
      change ((m-k : ℕ) : ℝ) / m = _
      rw [Nat.cast_sub hkm.le,sub_div,div_self hm'.ne']
    refine ⟨j,?_⟩
    rw [circleShift,eq,ite_eq_right (by linarith : ¬ u + (1 - (k : ℝ) / m) < 1)]
    linarith

theorem circle_cover_coupling (a : Set ℕ) (ν : ℕ → Measure Bool)
    [∀ n, IsProbabilityMeasure (ν n)] (d : ℝ) (hd : 0 < d)
    (hq : ∀ n ∈ a, d ≤ (ν n).real {true}) (hoff : ∀ n ∉ a, ν n {true} = 0) :
    ∃ m : ℕ, 0 < m ∧ 1 / (m : ℝ) ≤ d ∧
      (∀ j : Fin m, MeasurePreserving (circleSample a ν j)
        (Measure.infinitePi (fun _ : ℕ => circleUniform)) (Measure.infinitePi ν)) ∧
      ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ => circleUniform),
        a = ⋃ j : Fin m, bitsSupport (circleSample a ν j u) := by
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hd
  let m := k+1
  have hm : 0 < m := Nat.succ_pos k
  have hl : 1 / (m : ℝ) ≤ d := by simpa [m] using hk.le
  refine ⟨m,hm,hl,fun j => circleSample_preserves a ν hoff j,?_⟩
  have rep : ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ => circleUniform),
      ∀ n, u n ∈ Ico (0 : ℝ) 1 := by
    apply eventually_countable_forall.mpr
    intro n
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => circleUniform) n).quasiMeasurePreserving.ae
      (show ∀ᵐ x ∂circleUniform, x ∈ Ico (0 : ℝ) 1 from ae_restrict_mem measurableSet_Ico)
  filter_upwards [rep] with u hu
  ext n
  simp only [mem_iUnion,bitsSupport,mem_ofPred_eq,circleSample,circleBit,decide_eq_true_eq]
  constructor
  · intro hn
    obtain ⟨j,hj⟩ := circle_grid_hit hm (hu n)
    exact ⟨j,hn,hj.trans_le (hl.trans (hq n hn))⟩
  · rintro ⟨_,hn,_⟩
    exact hn

private theorem ideal_finite_union (K : BitIdeal ℕ) {m : ℕ} (S : Fin m → Set ℕ)
    (h : ∀ j, S j ∈ K.sets) : (⋃ j,S j) ∈ K.sets := by
  have fin (s : Finset (Fin m)) : (⋃ j ∈ s, S j) ∈ K.sets := by
    induction s using Finset.induction_on with
    | empty => simpa using K.empty_mem
    | insert j s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact K.union_mem (h j) ih
  simpa using fin Finset.univ

/-- All translates cannot have supports in K almost surely unless
their finite union, namely the entire prescribed coordinate set, is in K. -/
theorem circle_cover_mem (K : BitIdeal ℕ) (hK : K.Borel) (a : Set ℕ) (ν : ℕ → Measure Bool)
    [∀ n, IsProbabilityMeasure (ν n)] (d : ℝ) (hd : 0 < d)
    (hq : ∀ n ∈ a, d ≤ (ν n).real {true}) (hoff : ∀ n ∉ a, ν n {true} = 0)
    (h : ∀ᵐ b ∂Measure.infinitePi ν, bitsSupport b ∈ K.sets) : a ∈ K.sets := by
  obtain ⟨m,_,_,law,cover⟩ := circle_cover_coupling a ν d hd hq hoff
  have all : ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ => circleUniform),
      ∀ j : Fin m, bitsSupport (circleSample a ν j u) ∈ K.sets := by
    apply eventually_countable_forall.mpr
    intro j
    apply (ae_map_iff (law j).measurable.aemeasurable (p := fun b => bitsSupport b ∈ K.sets) hK).mp
    rw [(law j).map_eq]
    exact h
  obtain ⟨u,hu,eq⟩ := (all.and cover).exists
  rw [eq]
  exact ideal_finite_union K _ hu

end

#check circle_cover_mem
#print axioms circleSample_preserves
#print axioms circle_grid_hit
#print axioms circle_cover_coupling
#print axioms circle_cover_mem

end InvariantsUniversality.Resampling
