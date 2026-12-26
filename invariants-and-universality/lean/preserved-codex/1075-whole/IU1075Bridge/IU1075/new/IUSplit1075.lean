import IUMixing1075
import Mathlib.Tactic.Group

/-! Split an intertwiner for the two coordinate cocycles using fourth-power mixing. -/
namespace IU1075.Untwist
open Filter MeasureTheory Set Mixing
variable {X I D : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem exchange :
    MeasurePreserving (fun q : (X × X) × X × X => ((q.1.1,q.2.1),(q.1.2,q.2.2)))
      ((μ.prod μ).prod (μ.prod μ)) ((μ.prod μ).prod (μ.prod μ)) := by
  have a := measurePreserving_prodAssoc μ μ (μ.prod μ)
  have b := measurePreserving_prodAssoc μ μ μ
  have p : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
  have s := b.comp ((p.prod (MeasurePreserving.id μ)).comp (b.symm _))
  exact (a.symm _).comp (((MeasurePreserving.id μ).prod s).comp a)

theorem collision [Countable D] (f : X → D) :
    (μ.prod μ) {p | f p.1 = f p.2} ≠ 0 := by
  intro e
  have h : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, f x ≠ f y :=
    Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.mp e)
  have hh : ∀ᵐ y ∂μ, ∀ d : D, (∃ x, f x = d ∧ ∀ᵐ z ∂μ, f x ≠ f z) → d ≠ f y := by
    refine ae_all_iff.mpr fun d => ?_
    by_cases t : ∃ x, f x = d ∧ ∀ᵐ z ∂μ, f x ≠ f z
    · obtain ⟨x,rfl,hx⟩ := t
      exact hx.mono fun _ h _ => h
    · exact Eventually.of_forall fun _ a => (t a).elim
  obtain ⟨x,hx,hx'⟩ := (h.and hh).exists
  exact hx' (f x) ⟨x,rfl,hx⟩ rfl

variable [Group D] [Countable D] [MeasurableSpace D] [MeasurableSingletonClass D]

def square (J : X × X → D) (q : (X × X) × X × X) :=
  J (q.1.1,q.2.1) * (J (q.1.2,q.2.1))⁻¹ =
    J (q.1.1,q.2.2) * (J (q.1.2,q.2.2))⁻¹

theorem split_J [Infinite I] (A : I → X → X) (c : I → X → D)
    (ma : ∀ i, MeasurePreserving (A i) μ μ) (mix : Mix μ A)
    (J : X × X → D) (mJ : Measurable J)
    (rel : ∀ i, ∀ᵐ p ∂μ.prod μ,
      J (A i p.1,A i p.2) = c i p.1 * J p * (c i p.2)⁻¹) :
    ∃ a b : X → D, Measurable a ∧ Measurable b ∧
      ∀ᵐ p ∂μ.prod μ, J p = a p.1 * b p.2 := by
  let L := μ.prod μ
  let B := fun i => Prod.map (A i) (A i)
  have mb (i) : MeasurePreserving (B i) L L := (ma i).prod (ma i)
  have mix2 := product ma ma mix mix
  have mix4 := product mb mb mix2 mix2
  have pos : (L.prod L) {q | square J q} ≠ 0 := by
    intro z
    obtain ⟨p,hp⟩ := (Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.mp z)).exists
    exact collision (μ := μ) (fun y => J (p.1,y) * (J (p.2,y))⁻¹)
      (measure_eq_zero_iff_ae_notMem.mpr hp)
  have ms : MeasurableSet {q | square J q} := by
    unfold square
    apply measurableSet_eq_fun <;> fun_prop
  have sq : ∀ᵐ q ∂L.prod L, square J q := by
    apply zero_one mix4 ms _ pos
    intro i
    have f : MeasurePreserving Prod.fst L μ := measurePreserving_fst
    have s : MeasurePreserving Prod.snd L μ := measurePreserving_snd
    filter_upwards [(f.prod f).quasiMeasurePreserving.ae (rel i),
      (s.prod f).quasiMeasurePreserving.ae (rel i),
      (f.prod s).quasiMeasurePreserving.ae (rel i),
      (s.prod s).quasiMeasurePreserving.ae (rel i)] with q h₁ h₂ h₃ h₄
    change square J (B i q.1,B i q.2) = square J q
    simp only [square,B,Prod.map] at h₁ h₂ h₃ h₄ ⊢
    rw [h₁,h₂,h₃,h₄]
    simp [mul_assoc]
    simp [← mul_assoc]
  have sq' := exchange.quasiMeasurePreserving.ae sq
  obtain ⟨p,hp⟩ := (Measure.ae_ae_of_ae_prod sq').exists
  refine ⟨fun x => J (x,p.2), fun y => (J p)⁻¹ * J (p.1,y), by fun_prop, by fun_prop, ?_⟩
  filter_upwards [hp] with q h
  change J p * (J (q.1,p.2))⁻¹ = J (p.1,q.2) * (J q)⁻¹ at h
  calc
    J q = (J p * (J (q.1,p.2))⁻¹)⁻¹ * J (p.1,q.2) := by rw [h]; group
    _ = _ := by group

end IU1075.Untwist
