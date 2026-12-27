import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import IUAppendixA21TowerAlgebra

/-! The tower and disjoint-sum probability laws from Appendix A.2.1.
This module proves the actual half-mass ergodic-component split and the
single-tower obstruction on measurable events modulo null sets. -/

open Set Filter Function MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace IUAppendixA21TowerMeasure
open IUAppendixA21TowerAlgebra

universe u v
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]

private def tag (b : Bool) (x : X) : X × Bool := (x,b)

private theorem tag_embedding (b : Bool) : MeasurableEmbedding (tag (X := X) b) :=
  measurableEmbedding_prod_mk_right b

private theorem half_ne_zero : ((2 : ℝ≥0∞)⁻¹) ≠ 0 := by simp

/-- Exactly the two equal-mass levels of the printed tower. -/
noncomputable def towerLaw (μ : Measure X) : Measure (X × Bool) :=
  (2 : ℝ≥0∞)⁻¹ • μ.map (tag false) + (2 : ℝ≥0∞)⁻¹ • μ.map (tag true)

theorem ae_towerLaw_iff (μ : Measure X) {p : X × Bool → Prop} :
    (∀ᵐ z ∂towerLaw μ, p z) ↔
      (∀ᵐ x ∂μ, p (x,false)) ∧ (∀ᵐ x ∂μ, p (x,true)) := by
  unfold towerLaw
  rw [ae_add_measure_iff, ae_ennreal_smul_measure_iff half_ne_zero,
    ae_ennreal_smul_measure_iff half_ne_zero, (tag_embedding false).ae_map_iff,
    (tag_embedding true).ae_map_iff]
  rfl

instance (μ : Measure X) [IsProbabilityMeasure μ] : IsProbabilityMeasure (towerLaw μ) where
  measure_univ := by
    simp only [towerLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      (tag_embedding false).map_apply, (tag_embedding true).map_apply, preimage_univ,
      measure_univ, mul_one, ENNReal.inv_two_add_inv_two]

def level (b : Bool) : Set (X × Bool) := { z | z.2 = b }

theorem towerLaw_level (μ : Measure X) [IsProbabilityMeasure μ] (b : Bool) :
    towerLaw μ (level b) = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;>
    simp [towerLaw, level, tag, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      (tag_embedding false).map_apply, (tag_embedding true).map_apply, preimage]

theorem tower_measurable (T : Auto X X) (hT : Measurable T) : Measurable (tower T) := by
  change Measurable (fun z : X × Bool =>
    if z.2 then (T z.1,false) else (z.1,true))
  have h : MeasurableSet {z : X × Bool | z.2 = true} :=
    measurable_snd (measurableSet_singleton true)
  exact Measurable.ite h ((hT.comp measurable_fst).prodMk measurable_const)
    (measurable_fst.prodMk measurable_const)

theorem tower_preserving (T : Auto X X) (μ : Measure X) (hT : MeasurePreserving T μ μ) :
    MeasurePreserving (tower T) (towerLaw μ) (towerLaw μ) := by
  let hM := tower_measurable T hT.measurable
  refine ⟨hM, ?_⟩
  have h₀ : (tower T).toFun ∘ tag false = tag true := rfl
  have h₁ : (tower T).toFun ∘ tag true = tag false ∘ T.toFun := rfl
  change Measure.map (tower T).toFun (towerLaw μ) = towerLaw μ
  unfold towerLaw
  rw [Measure.map_add _ _ hM]
  simp only [Measure.map_smul _ hM.aemeasurable]
  rw [Measure.map_map hM (tag_embedding false).measurable,
    Measure.map_map hM (tag_embedding true).measurable, h₀, h₁,
    ← Measure.map_map (tag_embedding false).measurable hT.measurable, hT.map_eq,
    add_comm]

private def sectionAt (b : Bool) (s : Set (X × Bool)) : Set X := tag b ⁻¹' s

private theorem section_measurable {s : Set (X × Bool)} (hs : MeasurableSet s) (b : Bool) :
    MeasurableSet (sectionAt b s) := hs.preimage (tag_embedding b).measurable

/-- The two-step invariant algebra has four events, modulo null sets. -/
theorem tower_square_invariant_events (T : Auto X X) (μ : Measure X) (hT : Ergodic T μ)
    {s : Set (X × Bool)} (hs : MeasurableSet s)
    (inv : (fun z => tower T (tower T z)) ⁻¹' s =ᵐ[towerLaw μ] s) :
    s =ᵐ[towerLaw μ] ∅ ∨ s =ᵐ[towerLaw μ] univ ∨
      s =ᵐ[towerLaw μ] level false ∨ s =ᵐ[towerLaw μ] level true := by
  obtain ⟨i₀,i₁⟩ := (ae_towerLaw_iff μ).mp inv
  have f₀ : T ⁻¹' sectionAt false s =ᵐ[μ] sectionAt false s :=
    i₀.mono (fun x hx => by simpa only [mem_preimage, tower_square, sectionAt, tag] using hx)
  have f₁ : T ⁻¹' sectionAt true s =ᵐ[μ] sectionAt true s :=
    i₁.mono (fun x hx => by simpa only [mem_preimage, tower_square, sectionAt, tag] using hx)
  rcases hT.toPreErgodic.ae_empty_or_univ (section_measurable hs false).nullMeasurableSet f₀ with a | a
  all_goals
    rcases hT.toPreErgodic.ae_empty_or_univ (section_measurable hs true).nullMeasurableSet f₁ with b | b
  · left
    exact (ae_towerLaw_iff μ).mpr ⟨a,b⟩
  · apply Or.inr ∘ Or.inr ∘ Or.inr
    apply (ae_towerLaw_iff μ).mpr
    exact ⟨a.mono (fun x h => by simpa [sectionAt, tag, level] using h),
      b.mono (fun x h => by simpa [sectionAt, tag, level] using h)⟩
  · apply Or.inr ∘ Or.inr ∘ Or.inl
    apply (ae_towerLaw_iff μ).mpr
    exact ⟨a.mono (fun x h => by simpa [sectionAt, tag, level] using h),
      b.mono (fun x h => by simpa [sectionAt, tag, level] using h)⟩
  · apply Or.inr ∘ Or.inl
    exact (ae_towerLaw_iff μ).mpr ⟨a,b⟩

/-- An ergodic base gives an ergodic tower (no weak mixing assumption here). -/
theorem tower_ergodic (T : Auto X X) (μ : Measure X) (hT : Ergodic T μ) :
    Ergodic (tower T) (towerLaw μ) := by
  refine Ergodic.of_preimage_eq (tower_preserving T μ hT.toMeasurePreserving) ?_
  intro s hs h
  have h01 (x : X) : (x,true) ∈ s ↔ (x,false) ∈ s :=
    (Set.ext_iff.mp h) (x,false)
  have h10 (x : X) : (T x,false) ∈ s ↔ (x,true) ∈ s :=
    (Set.ext_iff.mp h) (x,true)
  have h₀ : T ⁻¹' sectionAt false s = sectionAt false s := by
    ext x
    exact (h10 x).trans (h01 x)
  have iso : sectionAt true s = sectionAt false s := Set.ext h01
  rw [eventuallyEmptyOrUniv_iff']
  rcases hT.toPreErgodic.ae_empty_or_univ
    (section_measurable hs false).nullMeasurableSet (Filter.EventuallyEq.of_eq h₀) with hE | hU
  · left
    refine (ae_towerLaw_iff μ).mpr ⟨hE, ?_⟩
    change sectionAt true s =ᵐ[μ] (∅ : Set X)
    simpa only [iso] using hE
  · right
    refine (ae_towerLaw_iff μ).mpr ⟨hU, ?_⟩
    change sectionAt true s =ᵐ[μ] (univ : Set X)
    simpa only [iso] using hU

private theorem sumLeftEmb : MeasurableEmbedding (@Sum.inl X Y) :=
  ⟨Sum.inl_injective, measurable_inl, fun _ hs => hs.inl_image⟩

private theorem sumRightEmb : MeasurableEmbedding (@Sum.inr X Y) :=
  ⟨Sum.inr_injective, measurable_inr, fun _ hs => hs.inr_image⟩

/-- The actual half-and-half sum; both entrants may have different carriers. -/
noncomputable def disjointLaw (μ : Measure X) (ν : Measure Y) : Measure (Sum X Y) :=
  (2 : ℝ≥0∞)⁻¹ • μ.map Sum.inl + (2 : ℝ≥0∞)⁻¹ • ν.map Sum.inr

theorem ae_disjointLaw_iff (μ : Measure X) (ν : Measure Y) {p : Sum X Y → Prop} :
    (∀ᵐ z ∂disjointLaw μ ν, p z) ↔
      (∀ᵐ x ∂μ, p (.inl x)) ∧ (∀ᵐ y ∂ν, p (.inr y)) := by
  unfold disjointLaw
  rw [ae_add_measure_iff, ae_ennreal_smul_measure_iff half_ne_zero,
    ae_ennreal_smul_measure_iff half_ne_zero, sumLeftEmb.ae_map_iff, sumRightEmb.ae_map_iff]

def leftSector : Set (Sum X Y) := Set.range Sum.inl
def rightSector : Set (Sum X Y) := Set.range Sum.inr

theorem disjointLaw_two_half_sectors (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    disjointLaw μ ν leftSector = (2 : ℝ≥0∞)⁻¹ ∧
      disjointLaw μ ν rightSector = (2 : ℝ≥0∞)⁻¹ := by
  have hLL : Sum.inl ⁻¹' (leftSector : Set (Sum X Y)) = univ := by ext x; simp [leftSector]
  have hLR : Sum.inr ⁻¹' (leftSector : Set (Sum X Y)) = ∅ := by ext x; simp [leftSector]
  have hRL : Sum.inl ⁻¹' (rightSector : Set (Sum X Y)) = ∅ := by ext x; simp [rightSector]
  have hRR : Sum.inr ⁻¹' (rightSector : Set (Sum X Y)) = univ := by ext x; simp [rightSector]
  constructor <;> simp only [disjointLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    sumLeftEmb.map_apply, sumRightEmb.map_apply, hLL, hLR, hRL, hRR,
    measure_empty, measure_univ, mul_zero, mul_one, add_zero, zero_add]

theorem disjoint_measurable (T : Auto X X) (U : Auto Y Y)
    (hT : Measurable T) (hU : Measurable U) : Measurable (disjoint T U) :=
  measurable_fun_sum (measurable_inl.comp hT) (measurable_inr.comp hU)

theorem disjoint_ergodic_on_both_components (T : Auto X X) (U : Auto Y Y)
    (μ : Measure X) (ν : Measure Y) (hT : Ergodic T μ) (hU : Ergodic U ν) :
    Ergodic (disjoint T U) (μ.map Sum.inl) ∧ Ergodic (disjoint T U) (ν.map Sum.inr) := by
  have hm := disjoint_measurable T U hT.1.measurable hU.1.measurable
  exact ⟨(measurable_inl.measurePreserving μ).ergodic_of_ergodic_semiconj hT hm (fun _ => rfl),
    (measurable_inr.measurePreserving ν).ergodic_of_ergodic_semiconj hU hm (fun _ => rfl)⟩

/-- There are exactly the two visible ergodic sectors, rather than just two
arbitrary sets with the right masses. Every invariant measurable event is the
empty, full, left, or right class modulo the actual mixture law. -/
theorem disjoint_invariant_events (T : Auto X X) (U : Auto Y Y)
    (μ : Measure X) (ν : Measure Y) (hT : Ergodic T μ) (hU : Ergodic U ν)
    {s : Set (Sum X Y)} (hs : MeasurableSet s)
    (inv : (disjoint T U) ⁻¹' s =ᵐ[disjointLaw μ ν] s) :
    s =ᵐ[disjointLaw μ ν] ∅ ∨ s =ᵐ[disjointLaw μ ν] univ ∨
      s =ᵐ[disjointLaw μ ν] leftSector ∨ s =ᵐ[disjointLaw μ ν] rightSector := by
  obtain ⟨h₀,h₁⟩ := (ae_disjointLaw_iff μ ν).mp inv
  have t₀ : T ⁻¹' (Sum.inl ⁻¹' s) =ᵐ[μ] Sum.inl ⁻¹' s := h₀
  have t₁ : U ⁻¹' (Sum.inr ⁻¹' s) =ᵐ[ν] Sum.inr ⁻¹' s := h₁
  rcases hT.toPreErgodic.ae_empty_or_univ (hs.preimage measurable_inl).nullMeasurableSet t₀ with a | a
  all_goals
    rcases hU.toPreErgodic.ae_empty_or_univ (hs.preimage measurable_inr).nullMeasurableSet t₁ with b | b
  · exact Or.inl ((ae_disjointLaw_iff μ ν).mpr ⟨a,b⟩)
  · refine Or.inr (Or.inr (Or.inr ((ae_disjointLaw_iff μ ν).mpr ?_)))
    exact ⟨a.mono (fun x h => by simpa [rightSector] using h),
      b.mono (fun x h => by simpa [rightSector] using h)⟩
  · refine Or.inr (Or.inr (Or.inl ((ae_disjointLaw_iff μ ν).mpr ?_)))
    exact ⟨a.mono (fun x h => by simpa [leftSector] using h),
      b.mono (fun x h => by simpa [leftSector] using h)⟩
  · exact Or.inr (Or.inl ((ae_disjointLaw_iff μ ν).mpr ⟨a,b⟩))

/-- Instantiation at the two literal towers over the supplied ergodic bases. -/
theorem doubled_tower_two_half_ergodic_components (T : Auto X X) (U : Auto Y Y)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hT : Ergodic T μ) (hU : Ergodic U ν) :
    (disjointLaw (towerLaw μ) (towerLaw ν) leftSector = (2 : ℝ≥0∞)⁻¹ ∧
     disjointLaw (towerLaw μ) (towerLaw ν) rightSector = (2 : ℝ≥0∞)⁻¹) ∧
     Ergodic (disjoint (tower T) (tower U)) ((towerLaw μ).map Sum.inl) ∧
     Ergodic (disjoint (tower T) (tower U)) ((towerLaw ν).map Sum.inr) :=
  ⟨disjointLaw_two_half_sectors (towerLaw μ) (towerLaw ν),
    disjoint_ergodic_on_both_components (tower T) (tower U) (towerLaw μ) (towerLaw ν)
      (tower_ergodic T μ hT) (tower_ergodic U ν hU)⟩

/-- Measurable events modulo equality almost everywhere, on the actual law. -/
private def eventSetoid (μ : Measure X) : Setoid {s : Set X // MeasurableSet s} where
  r a b := a.val =ᵐ[μ] b.val
  iseqv := ⟨fun _ => EventuallyEq.rfl, fun h => h.symm, fun h j => h.trans j⟩

private abbrev Events (μ : Measure X) := Quotient (eventSetoid μ)

private def asEvent (μ : Measure X) (s : Set X) (hs : MeasurableSet s) : Events μ :=
  Quotient.mk _ ⟨s, hs⟩

private def pullEvent {f : X → X} {μ : Measure X} (hf : MeasurePreserving f μ μ) :
    Events μ → Events μ :=
  Quotient.lift (fun s => asEvent μ (f ⁻¹' s.val) (hf.measurable s.property))
    (fun _ _ e => Quotient.sound (hf.quasiMeasurePreserving.preimage_ae_eq e))

private theorem pullEvent_injective {f : X → X} {μ : Measure X} (hf : MeasurePreserving f μ μ) :
    Function.Injective (pullEvent hf) := by
  intro a b
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b =>
      intro e
      apply Quotient.sound
      change a.val =ᵐ[μ] b.val
      have ep : f ⁻¹' a.val =ᵐ[μ] f ⁻¹' b.val := Quotient.exact e
      obtain ⟨l,r⟩ := ae_eq_set.mp ep
      apply ae_eq_set.mpr
      constructor
      · rw [← hf.measure_preimage (a.property.diff b.property).nullMeasurableSet, preimage_sdiff]
        exact l
      · rw [← hf.measure_preimage (b.property.diff a.property).nullMeasurableSet, preimage_sdiff]
        exact r

private theorem level_measurable (b : Bool) : MeasurableSet (level (X := X) b) :=
  measurable_snd (measurableSet_singleton b)

omit [MeasurableSpace X] in
private theorem tower_preimage_level (T : Auto X X) (b : Bool) :
    (tower T) ⁻¹' level b = level (!b) := by
  ext z
  rcases z with ⟨x,d⟩
  change (if d then (T x,false) else (x,true)).2 = b ↔ d = !b
  cases d <;> cases b <;> simp

private theorem levels_not_ae_equal (μ : Measure X) [IsProbabilityMeasure μ] :
    ¬ level false =ᵐ[towerLaw μ] level true := by
  intro h
  have w := (ae_towerLaw_iff μ).mp h
  have z : ∀ᵐ x ∂μ, False := w.1.mono (fun _ hx => by simp [level] at hx)
  simp [ae_iff] at z

/-- Actual rootlessness modulo null sets. Even an arbitrary measure-preserving
self-map cannot square a.e. to the tower over an ergodic probability base. -/
theorem tower_no_measure_preserving_ae_square (T : Auto X X) (μ : Measure X)
    [IsProbabilityMeasure μ] (hT : Ergodic T μ) :
    ¬ ∃ S : X × Bool → X × Bool, MeasurePreserving S (towerLaw μ) (towerLaw μ) ∧
      (fun x => S (S x)) =ᵐ[towerLaw μ] (tower T) := by
  rintro ⟨S, hS, sq⟩
  let η := towerLaw μ
  let H := tower_preserving T μ hT.toMeasurePreserving
  let a := asEvent η (level false) (level_measurable false)
  let b := asEvent η (level true) (level_measurable true)
  let z := asEvent η (∅ : Set (X × Bool)) MeasurableSet.empty
  let o := asEvent η (univ : Set (X × Bool)) MeasurableSet.univ
  have az : a ≠ z := by
    intro e
    have g : level false =ᵐ[η] ∅ := Quotient.exact e
    have hm : η (level false) = 0 := (measure_congr g).trans measure_empty
    exact half_ne_zero ((towerLaw_level μ false).symm.trans hm)
  have ao : a ≠ o := by
    intro e
    have g : level false =ᵐ[η] univ := Quotient.exact e
    have hm : η (level false) = 1 := (measure_congr g).trans measure_univ
    exact ENNReal.one_half_lt_one.ne ((towerLaw_level μ false).symm.trans hm)
  have ab : a ≠ b := fun e => levels_not_ae_equal μ (Quotient.exact e)
  have rab : pullEvent H a = b := by
    apply Quotient.sound
    exact EventuallyEq.of_eq (tower_preimage_level T false)
  have rba : pullEvent H b = a := by
    apply Quotient.sound
    exact EventuallyEq.of_eq (tower_preimage_level T true)
  have four : ∀ e, pullEvent H (pullEvent H e) = e → e = z ∨ e = o ∨ e = a ∨ e = b := by
    intro e
    induction e using Quotient.inductionOn with
    | h s =>
      intro eq
      have hfix : (fun p => tower T (tower T p)) ⁻¹' s.val =ᵐ[η] s.val :=
        Quotient.exact eq
      rcases tower_square_invariant_events T μ hT s.property hfix with k | k | k | k
      · exact Or.inl (Quotient.sound k)
      · exact Or.inr (Or.inl (Quotient.sound k))
      · exact Or.inr (Or.inr (Or.inl (Quotient.sound k)))
      · exact Or.inr (Or.inr (Or.inr (Quotient.sound k)))
  have s0 : pullEvent hS z = z := by
    apply Quotient.sound
    exact EventuallyEq.of_eq (preimage_empty)
  have s1 : pullEvent hS o = o := by
    apply Quotient.sound
    exact EventuallyEq.of_eq (preimage_univ)
  have ss : ∀ e, pullEvent hS (pullEvent hS e) = pullEvent H e := by
    intro e
    induction e using Quotient.inductionOn with
    | h s =>
      apply Quotient.sound
      exact sq.preimage s.val
  exact no_square_of_two_swapped_events (pullEvent H) z o a b az ao ab rab rba four
    ⟨pullEvent hS, pullEvent_injective hS, s0, s1, ss⟩

end IUAppendixA21TowerMeasure
