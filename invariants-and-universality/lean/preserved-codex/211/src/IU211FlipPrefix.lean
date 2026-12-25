import IURowPermutation211
import Mathlib.Data.Nat.Bits

/-! Finite bit tests for the fair array law in Least-Supports.tex, §2.1. -/
open Set Function Filter MeasureTheory
open scoped ENNReal symmDiff Topology
noncomputable section
namespace InvariantsUniversality.RowCore
open InvariantsUniversality.RowPermutation

/-- Finite binary read, with the first coordinate as the low bit. -/
def maskPrefix : ℕ → C → ℕ
  | 0, _ => 0
  | n+1, b => Nat.bit (b 0) (maskPrefix n (fun i => b (i+1)))

lemma maskPrefix_bit {n j : ℕ} (h : j < n) (b : C) :
    (maskPrefix n b).testBit j = b j := by
  induction n generalizing j b with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ j => rw [maskPrefix, Nat.testBit_bit_succ]; exact ih (by omega) _

variable {q : ℕ → Ω → Ω} {v : Ω → Ω}

/-- Agreement on each finite set of input bits gives agreement in probability
for a Borel Boolean read. The two arrays may be dependent. -/
theorem flip_bit_transfer (mq : ∀ n, MeasurePreserving (q n) μ μ)
    (mv : MeasurePreserving v μ μ)
    (eq : ∀ i j, ∀ᶠ n in atTop, ∀ x, q n x i j = v x i j)
    {b : Ω → Bool} (mb : Measurable b) :
    Tendsto (fun n => μ.real {x | b (q n x) ≠ b (v x)}) atTop (𝓝 0) := by
  let u := @uncurry ℕ ℕ Bool
  let E := b ⁻¹' {true}
  have me : MeasurableSet E := mb (measurableSet_singleton _)
  have mu : Measurable u := measurable_uncurry
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨t,ht,h⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := μ.map u) isSetRing_measurableCylinders
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr
      (univ_mem_measurableCylinders (fun _ : ℕ × ℕ => Bool)), by simp⟩
    generateFrom_measurableCylinders.symm (measurable_curry me)
    (ENNReal.ofReal_pos.mpr (show 0 < ε/2 by positivity))
  obtain ⟨W,T,mT,rfl⟩ := (mem_measurableCylinders t).mp ht
  let A := u ⁻¹' cylinder W T
  have md := (mu (mT.cylinder W)).symmDiff me
  rw [Measure.map_apply mu ((mT.cylinder W).symmDiff (measurable_curry me)),
      preimage_symmDiff] at h
  have hsmall : μ.real (A ∆ E) < ε/2 := ENNReal.toReal_lt_of_lt_ofReal h
  have close {w : Ω → Ω} (mw : MeasurePreserving w μ μ) :
      μ.real (w ⁻¹' (A ∆ E)) < ε/2 := by
    rw [measureReal_def, mw.measure_preimage md.nullMeasurableSet]
    exact hsmall
  have he : ∀ᶠ n in atTop, ∀ ij ∈ W, ∀ x, q n x ij.1 ij.2 = v x ij.1 ij.2 :=
    (W.eventually_all).mpr fun i _ => eq i.1 i.2
  filter_upwards [he] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  have sub : {x | b (q n x) ≠ b (v x)} ⊆
      q n ⁻¹' (A ∆ E) ∪ v ⁻¹' (A ∆ E) := by
    intro x hx
    have same : q n x ∈ A ↔ v x ∈ A := by
      change W.restrict (u (q n x)) ∈ T ↔ W.restrict (u (v x)) ∈ T
      rw [show W.restrict (u (q n x)) = W.restrict (u (v x)) from
        funext fun ij => hn ij ij.property x]
    change b (q n x) ≠ b (v x) at hx
    simp only [mem_union,mem_preimage,Set.symmDiff_def,Set.mem_sdiff,same,E,mem_singleton_iff]
    cases hb : b (q n x) <;> cases hc : b (v x) <;> simp_all <;> tauto
  apply lt_of_le_of_lt ((measureReal_mono sub).trans (measureReal_union_le _ _))
  linarith [close (mq n), close mv]

/-- Transfer a uniform collision bound, one finite output prefix at a time. -/
theorem flip_prefix_transfer (mq : ∀ n, MeasurePreserving (q n) μ μ)
    (mv : MeasurePreserving v μ μ)
    (eq : ∀ i j, ∀ᶠ n in atTop, ∀ x, q n x i j = v x i j)
    {f : Ω → C} (mf : Measurable f) {p : ℝ}
    (hp : ∀ n, p ≤ μ.real {x | f x = f (q n x)}) :
    p ≤ μ.real {x | f x = f (v x)} := by
  let H (k : ℕ) := {x | ∀ j : Fin k, f x j = f (v x) j}
  have mh (k) : MeasurableSet (H k) := by
    simp only [H,ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      measurableSet_eq_fun (mf.eval (a := j.val)) ((mf.comp mv.measurable).eval (a := j.val))
  have anti : Antitone H := fun _ _ h _ hx j => hx (Fin.castLE h j)
  have allH : {x | f x = f (v x)} = ⋂ k, H k := by
    ext x
    rw [mem_iInter]
    exact ⟨fun h _ j => congrFun h j, fun h => funext fun j =>
      h (j+1) ⟨j,Nat.lt_succ_self j⟩⟩
  rw [allH]
  have t := tendsto_measure_iInter_atTop (μ := μ) (fun k => (mh k).nullMeasurableSet)
    anti ⟨0,measure_ne_top _ _⟩
  apply ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp t)
  intro k
  let bad (n : ℕ) (j : Fin k) := {x | f (q n x) j ≠ f (v x) j}
  have tz : Tendsto (fun n => ∑ j, μ.real (bad n j)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun j _ =>
        flip_bit_transfer mq mv eq (mf.eval (a := j.val))
  change p ≤ μ.real (H k)
  rw [← add_zero (μ.real (H k))]
  apply ge_of_tendsto' (tendsto_const_nhds.add tz)
  intro n
  have sub : {x | f x = f (q n x)} ⊆ H k ∪ ⋃ j, bad n j := by
    intro x hx
    refine or_iff_not_imp_left.mpr fun h => ?_
    change ¬ ∀ j : Fin k, f x j = f (v x) j at h
    obtain ⟨j,hj⟩ := not_forall.mp h
    exact mem_iUnion.mpr ⟨j,fun e => hj ((congrFun hx j).trans e)⟩
  exact (hp n).trans ((measureReal_mono sub).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_iUnion_fintype_le _))))

end InvariantsUniversality.RowCore
