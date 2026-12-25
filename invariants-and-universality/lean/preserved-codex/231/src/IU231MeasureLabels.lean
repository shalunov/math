import IU231ProductMaps
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-! Least-Supports.tex, §2.3.1, probability realization. Read both
independent inputs with the same factor labels. Pair the labels on
each finite cylinder before taking the pointwise disagreement. -/

open Set Function MeasureTheory
open InvariantsUniversality.PrimeExtension
open scoped Classical ENNReal

namespace InvariantsUniversality.Resampling

noncomputable section

/-- Pairing two independent bit tapes gives a product of the coordinate
pair laws. The finite-dimensional identification is the ordinary
finite product equivalence, including the empty cylinder. -/
private theorem label_pairing (m : ℕ → Measure Bool) [∀ i, IsProbabilityMeasure (m i)] :
    MeasurePreserving (fun p : Cantor × Cantor => fun i => (p.1 i,p.2 i))
      ((Measure.infinitePi m).prod (Measure.infinitePi m))
      (Measure.infinitePi (fun i => (m i).prod (m i))) := by
  let zip (p : Cantor × Cantor) (i : ℕ) := (p.1 i,p.2 i)
  have mz : Measurable zip := measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨mz,Measure.eq_infinitePi _ ?_⟩
  intro s t ht
  let proj (x : Cantor) : s → Bool := fun j => x j
  let ν (j : s) := m j
  let M := Measure.infinitePi m
  have mp : Measurable proj := measurable_pi_iff.mpr fun j => measurable_pi_apply j.val
  have law : M.map proj = Measure.pi ν := Measure.infinitePi_map_restrict m
  have marg : MeasurePreserving (Prod.map proj proj) (M.prod M)
      ((Measure.pi ν).prod (Measure.pi ν)) := by
    refine ⟨mp.prodMap mp,?_⟩
    rw [← Measure.map_prod_map M M mp mp,law]
  have joint := (measurePreserving_arrowProdEquivProdArrow Bool Bool s ν ν).symm.comp marg
  let T (j : s) := t j
  have mt : MeasurableSet (univ.pi T) := MeasurableSet.univ_pi fun j => ht j
  have e : zip ⁻¹' Set.pi (s : Set ℕ) t =
      (fun p : Cantor × Cantor => fun j : s => (p.1 j,p.2 j)) ⁻¹' univ.pi T := by
    ext p
    simp only [mem_preimage,Set.mem_pi,mem_univ,forall_true_left,zip,T]
    exact ⟨fun h j => h j j.property, fun h i hi => h ⟨i,hi⟩⟩
  rw [Measure.map_apply mz (MeasurableSet.pi s.countable_toSet (fun i _ => ht i)),e]
  apply (joint.measure_preimage mt.nullMeasurableSet).trans
  rw [Measure.pi_pi]
  exact Finset.prod_attach s (fun i => (m i).prod (m i) (t i))

private theorem disagreement_probability (m : Measure Bool) [IsProbabilityMeasure m] :
    ((m.prod m).map (fun z : Bool × Bool => xor z.1 z.2)).real {true} =
      2 * m.real {true} * (1 - m.real {true}) := by
  let A : Set Bool := {true}
  have ma : MeasurableSet A := measurableSet_singleton _
  have e : (fun z : Bool × Bool => xor z.1 z.2) ⁻¹' {true} =
      (A ×ˢ Aᶜ) ∪ (Aᶜ ×ˢ A) := by
    ext ⟨x,y⟩
    cases x <;> cases y <;> simp [A]
  have d : Disjoint (A ×ˢ Aᶜ) (Aᶜ ×ˢ A) :=
    disjoint_left.mpr fun _ h k => k.1 h.1
  have h : m.real A + m.real Aᶜ = 1 := by
    rw [measureReal_add_measureReal_compl ma,probReal_univ]
  have g : m.real Aᶜ = 1 - m.real A := by linarith
  rw [Measure.real,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),e]
  change (m.prod m).real ((A ×ˢ Aᶜ) ∪ (Aᶜ ×ˢ A)) = 2 * m.real A * (1 - m.real A)
  rw [measureReal_union d (ma.compl.prod ma),measureReal_prod_prod,measureReal_prod_prod,g]
  ring

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- The actual disagreement law, with the printed bound
2δ(1−δ) on the mask and no disagreements off it. -/
theorem measure_labels_product (c : ∀ i, X i → Bool)
    (mc : ∀ i, Measurable (c i)) (δ : ℝ) (hδ : 0 < δ)
    (bound : ∀ i, δ ≤ (μ i).real ((c i) ⁻¹' {true}) ∧
      (μ i).real ((c i) ⁻¹' {true}) ≤ 1 - δ)
    (a : Set ℕ) :
    ∃ (ν : ℕ → Measure Bool) (d : ℝ), (∀ i, IsProbabilityMeasure (ν i)) ∧
      0 < d ∧ (∀ i ∈ a, d ≤ (ν i).real {true}) ∧ (∀ i ∉ a, ν i {true} = 0) ∧
      MeasurePreserving (fun p : Pair X => fun i =>
        xor (c i (p.1 i)) (c i (splice a p.1 p.2 i))) (pairLaw μ) (Measure.infinitePi ν) := by
  let m (i : ℕ) := (μ i).map (c i)
  let _ : ∀ i, IsProbabilityMeasure (m i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (mc i).aemeasurable).mpr inferInstance
  let read (x : Bank X) (i : ℕ) := c i (x i)
  have mr : Measurable read := measurable_pi_iff.mpr fun i =>
    (mc i).comp (measurable_pi_apply i)
  have law : (Measure.infinitePi μ).map read = Measure.infinitePi m :=
    Measure.infinitePi_map_pi μ mc
  have both : MeasurePreserving (Prod.map read read) (pairLaw μ)
      ((Measure.infinitePi m).prod (Measure.infinitePi m)) := by
    refine ⟨mr.prodMap mr,?_⟩
    rw [pairLaw,← Measure.map_prod_map _ _ mr mr,law]
  let b (i : ℕ) (z : Bool × Bool) := xor z.1 (if i ∈ a then z.2 else z.1)
  let ν (i : ℕ) := ((m i).prod (m i)).map (b i)
  have mb (i) : Measurable (b i) := measurable_of_countable _
  refine ⟨ν,2*δ*(1-δ),fun i =>
    (Measure.isProbabilityMeasure_map_iff (mb i).aemeasurable).mpr inferInstance,?_,?_,?_,?_⟩
  · have hd : 0 < 1 - δ := hδ.trans_le ((bound 0).1.trans (bound 0).2)
    exact mul_pos (mul_pos (by norm_num) hδ) hd
  · intro i hi
    have e : (m i).real {true} = (μ i).real ((c i) ⁻¹' {true}) :=
      congrArg ENNReal.toReal (Measure.map_apply (mc i) (measurableSet_singleton _))
    have hb : b i = (fun z : Bool × Bool => xor z.1 z.2) := by
      funext z
      simp only [b,ite_eq_left hi]
    unfold ν
    rw [hb,disagreement_probability,e]
    have hd := mul_nonneg (sub_nonneg.mpr (bound i).1) (sub_nonneg.mpr (bound i).2)
    nlinarith
  · intro i hi
    have e : (b i) ⁻¹' {true} = ∅ := by
      ext z
      simp [b,hi]
    unfold ν
    rw [Measure.map_apply (mb i) (measurableSet_singleton _),e,measure_empty]
  · have pm : MeasurePreserving (fun z : ℕ → Bool × Bool => fun i => b i (z i))
        (Measure.infinitePi (fun i => (m i).prod (m i))) (Measure.infinitePi ν) :=
      ⟨measurable_pi_iff.mpr fun i => (mb i).comp (measurable_pi_apply i),
       Measure.infinitePi_map_pi _ mb⟩
    have e : (fun p : Pair X => fun i => xor (c i (p.1 i)) (c i (splice a p.1 p.2 i))) =
        (fun p : Pair X => fun i => b i (read p.1 i,read p.2 i)) := by
      funext p i
      by_cases h : i ∈ a <;> simp [b,read,splice,h]
    rw [e]
    exact pm.comp ((label_pairing m).comp both)

#print axioms measure_labels_product

end
end InvariantsUniversality.Resampling
