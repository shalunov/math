import GraphMatch
import Residual
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.MeasureTheory.Measure.Prod

open Set MeasureTheory
open scoped ENNReal

namespace RNC

variable {X : Type} [MeasurableSpace X]

/-- The mass left after all steps is bounded by each finite-stage residual. -/
theorem accumulate (u a : ℕ → Measure X)
    (step : ∀ n, a n + u (n+1) = u n) :
    Measure.sum a ≤ u 0 ∧ ∀ n, u 0 - Measure.sum a ≤ u n := by
  have prefix_eq (n : ℕ) : (∑ k ∈ Finset.range n, a k) + u n = u 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, add_assoc, step n, ih]
  have bound : Measure.sum a ≤ u 0 := by
    apply Measure.le_iff.mpr
    intro t ht
    rw [Measure.sum_apply _ ht, ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun n => ?_
    rw [← Measure.finsetSum_apply, ← prefix_eq n]
    exact Measure.le_add_right le_rfl _
  refine ⟨bound, fun n => Measure.sub_le_of_le_add ?_⟩
  rw [← prefix_eq n, add_comm (u n)]
  apply add_le_add_left
  refine Measure.le_iff.mpr fun t ht => ?_
  rw [Measure.finsetSum_apply, Measure.sum_apply _ ht, ENNReal.tsum_eq_iSup_nat]
  exact le_iSup (fun m : ℕ => ∑ k ∈ Finset.range m, a k t) n

private structure Residues (X : Type) [MeasurableSpace X] where
  l : Measure X
  r : Measure X
  fl : IsFiniteMeasure l
  fr : IsFiniteMeasure r

private theorem extract_parts (c : ℕ → Chart X) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ a : ℕ → Measure X,
      Measure.sum a ≤ μ ∧ Measure.sum (fun n => (a n).map (c n).f) ≤ ν ∧
      (∀ n, a n (c n).sᶜ = 0) ∧
      (∀ n, ∃ S : Set X, MeasurableSet S ∧ (μ - Measure.sum a) Sᶜ = 0 ∧
        (ν - Measure.sum (fun k => (a k).map (c k).f)) ((c n).f '' (S ∩ (c n).s)) = 0) := by
  have exists_part (n : ℕ) (v : Residues X) :=
    @match_chart X _ (c n) v.l v.r v.fl v.fr
  choose part hp using exists_part
  let next (n : ℕ) (v : Residues X) : Residues X :=
    ⟨v.l - part n v, v.r - (part n v).map (c n).f,
      @Measure.isFiniteMeasure_sub _ _ _ _ v.fl, @Measure.isFiniteMeasure_sub _ _ _ _ v.fr⟩
  let v : ℕ → Residues X := Nat.rec ⟨μ, ν, inferInstance, inferInstance⟩ next
  let a (n : ℕ) := part n (v n)
  let b (n : ℕ) := (a n).map (c n).f
  have hl (n) : a n + (v (n+1)).l = (v n).l := by
    have := (v n).fl
    have ha : a n ≤ (v n).l := (hp n (v n)).1
    have := isFiniteMeasure_of_le _ ha
    rw [add_comm]
    exact Measure.sub_add_cancel_of_le ha
  have hr (n) : b n + (v (n+1)).r = (v n).r := by
    have := (v n).fr
    have hb : b n ≤ (v n).r := (hp n (v n)).2.2.1
    have := isFiniteMeasure_of_le _ hb
    rw [add_comm]
    exact Measure.sub_add_cancel_of_le hb
  obtain ⟨hla, hla'⟩ := accumulate (fun n => (v n).l) a hl
  obtain ⟨hrb, hrb'⟩ := accumulate (fun n => (v n).r) b hr
  refine ⟨a, hla, hrb, fun n => (hp n (v n)).2.1, fun n => ?_⟩
  obtain ⟨S, hS, hL, hR⟩ := (hp n (v n)).2.2.2
  exact ⟨S, hS, nonpos_iff_eq_zero.mp ((hla' (n+1) _).trans_eq hL),
    nonpos_iff_eq_zero.mp ((hrb' (n+1) _).trans_eq hR)⟩

/-- Agreement on saturated Borel events already suffices to couple on the
relation itself, provided the relation is covered by countably many charts. -/
theorem graph_coupling [StandardBorelSpace X]
    (R : X → X → Prop) (hR : Equivalence R) (c : ℕ → Chart X)
    (hs : ∀ n x, x ∈ (c n).s → R x ((c n).f x))
    (hc : ∀ x y, R x y → ∃ n, x ∈ (c n).s ∧ (c n).f x = y)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (he : ∀ S : Set X, MeasurableSet S → (∀ x y, R x y → (x ∈ S ↔ y ∈ S)) → μ S = ν S) :
    ∃ γ : Measure (X × X), IsProbabilityMeasure γ ∧ γ.map Prod.fst = μ ∧
      γ.map Prod.snd = ν ∧ (∀ᵐ z ∂γ, R z.1 z.2) := by
  obtain ⟨a, hμ, hν, hdom, sep⟩ := extract_parts c μ ν
  let b (n : ℕ) := (a n).map (c n).f
  have := isFiniteMeasure_of_le _ hμ
  have := isFiniteMeasure_of_le _ hν
  have agree (S : Set X) (hm : MeasurableSet S)
      (hi : ∀ x y, R x y → (x ∈ S ↔ y ∈ S)) :
      (μ - Measure.sum a) S = (ν - Measure.sum b) S := by
    rw [Measure.sub_apply hm hμ, Measure.sub_apply hm hν, he S hm hi,
      Measure.sum_apply _ hm, Measure.sum_apply _ hm]
    congr 1
    refine tsum_congr fun n => ?_
    rw [Measure.map_apply (c n).hf hm]
    have hd : ∀ᵐ x ∂a n, x ∈ (c n).s := hdom n
    exact measure_congr (hd.mono fun x hx => propext (hi _ _ (hs n x hx)))
  obtain ⟨hL, hR0⟩ := residual_zero R hR c hs hc _ _ agree sep
  have ha := Measure.sub_add_cancel_of_le hμ
  have hb := Measure.sub_add_cancel_of_le hν
  rw [hL, zero_add] at ha
  rw [hR0, zero_add] at hb
  let g (n : ℕ) (x : X) := (x, (c n).f x)
  have hg (n : ℕ) : Measurable (g n) := measurable_id.prodMk (c n).hf
  let γ := Measure.sum fun n => (a n).map (g n)
  have fst : γ.map Prod.fst = μ := by
    rw [Measure.map_sum measurable_fst.aemeasurable, ← ha]
    exact congrArg Measure.sum (funext fun n => (Measure.map_map measurable_fst (hg n)).trans
      Measure.map_id)
  have snd : γ.map Prod.snd = ν := by
    rw [Measure.map_sum measurable_snd.aemeasurable, ← hb]
    exact congrArg Measure.sum (funext fun n => Measure.map_map measurable_snd (hg n))
  have prob : IsProbabilityMeasure γ := by
    apply (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
    rw [fst]
    infer_instance
  refine ⟨γ, prob, fst, snd, Measure.ae_sum_iff.mpr fun n => ?_⟩
  have emb : MeasurableEmbedding (g n) :=
    (hg n).measurableEmbedding (fun _ _ h => congrArg Prod.fst h)
  have hd : ∀ᵐ x ∂a n, x ∈ (c n).s := hdom n
  exact emb.ae_map_iff.mpr (hd.mono (hs n))

end RNC
