import IU981Analytic
import IU981Names
import IU981LawNames

/-! The open-layer test in the last paragraph on printed p. 151.
All tests are made on every section, using the very same probability. -/

namespace InvariantsUniversality.DoubleLarge
open Set Filter MeasureTheory
open CompactIncompatibility.TreeLower
open scoped Classical

def fiber (S : Set (B × B)) (s : B) : Set B := {y | (s,y) ∈ S}

def Large (μ : ProbabilityMeasure B) (S : Set (B × B)) : Prop :=
  ∀ s, fiber S s ∈ residual B ∧ (μ : Measure B) (fiber S s) = 1

theorem field_gdelta (g : Layers) : IsGδ (field g) :=
  IsGδ.iInter_of_isOpen (open_layer g)

theorem has_layers {S : Set (B × B)} (hS : IsGδ S) : ∃ g, field g = S := by
  obtain ⟨f,_,hf⟩ := name_joint (Prod.snd ⁻¹' S) (hS.preimage continuous_snd)
  exact ⟨f 0,hf 0⟩

def CheckLayer (μ : ProbabilityMeasure B) (g : Layers) (s : B) (n : ℕ) : Prop :=
  Dense (fiber (layer g n) s) ∧ (μ : Measure B) (fiber (layer g n) s) = 1

theorem large_iff (μ : ProbabilityMeasure B) (g : Layers) :
    Large μ (field g) ↔ ∀ s n, CheckLayer μ g s n := by
  have ho (s : B) (n : ℕ) : IsOpen (fiber (layer g n) s) :=
    (open_layer g n).preimage (continuous_const.prodMk continuous_id)
  have he (s : B) : fiber (field g) s = ⋂ n, fiber (layer g n) s := by
    ext; simp [fiber,field]
  constructor
  · intro h s n
    have sub : fiber (field g) s ⊆ fiber (layer g n) s := he s ▸ iInter_subset _ n
    refine ⟨(dense_of_mem_residual (h s).1).mono sub,?_⟩
    exact one_le_prob_iff.mp ((h s).2.symm.le.trans (measure_mono sub))
  · intro h s
    rw [he]
    refine ⟨countable_iInter_mem.mpr fun n => residual_of_dense_open (ho s n) (h s n).1,?_⟩
    rw [← mem_ae_iff_prob_eq_one (MeasurableSet.iInter fun n => (ho s n).measurableSet)]
    exact countable_iInter_mem.mpr fun n =>
      (mem_ae_iff_prob_eq_one (ho s n).measurableSet).mpr (h s n).2

theorem dense_test (n : ℕ) :
    MeasurableSet {p : Layers × B | Dense (fiber (layer p.1 n) p.2)} := by
  let U (w : List ℕ) := {p : Layers × B |
    (wordCylinder w).Nonempty → (wordCylinder w ∩ fiber (layer p.1 n) p.2).Nonempty}
  have hU (w : List ℕ) : IsOpen (U w) := by
    by_cases h : (wordCylinder w).Nonempty
    · have he : U w = ⋃ y ∈ wordCylinder w, {p : Layers × B | (p.2,y) ∈ layer p.1 n} := by
        ext p
        simp only [U,mem_ofPred_eq,h,true_implies]
        simp [Set.Nonempty,fiber]
      rw [he]
      exact isOpen_iUnion fun y => isOpen_iUnion fun _ =>
        (joint_layer n).preimage (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    · simp only [U,h,false_implies,Set.ofPred_true]
      exact isOpen_univ
  rw [show {p : Layers × B | Dense (fiber (layer p.1 n) p.2)} = ⋂ w, U w by
    ext p; simp [wordCylinder_basis.dense_iff,U]]
  exact MeasurableSet.iInter fun w => (hU w).measurableSet

/-- A naming system for the law is total and covers all probabilities. -/
def NamesLaws (L : B → ProbabilityMeasure B) : Prop :=
  Function.Surjective L ∧
    ∀ {X : Type} [MeasurableSpace X], ∀ U : Set (X × B), MeasurableSet U →
      Measurable (fun p : B × X => (L p.1 : Measure B) {y | (p.2,y) ∈ U})

theorem checkLayer_measurable {L : B → ProbabilityMeasure B} (hL : NamesLaws L) (n : ℕ) :
    MeasurableSet {p : B × Layers × B | CheckLayer (L p.1) p.2.1 p.2.2 n} := by
  have : BorelSpace (Layers × B) := by infer_instance
  have : PolishSpace ((Layers × B) × B) := by constructor
  let U := {p : (Layers × B) × B | (p.1.2,p.2) ∈ layer p.1.1 n}
  have hu : IsOpen U :=
    (joint_layer n).preimage (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  exact ((dense_test n).preimage measurable_snd).inter
    (measurableSet_eq_fun (hL.2 U hu.measurableSet) measurable_const)

theorem large_ca {L : B → ProbabilityMeasure B} (hL : NamesLaws L) :
    CA (fun p : B × Layers => Large (L p.1) (field p.2)) := by
  have : BorelSpace (B × Layers) := by infer_instance
  have : PolishSpace ((B × Layers) × B) := by constructor
  let V := {p : B × Layers × B | ∀ n, CheckLayer (L p.1) p.2.1 p.2.2 n}
  have hv : MeasurableSet V := by
    rw [show V = ⋂ n, {p : B × Layers × B | CheckLayer (L p.1) p.2.1 p.2.2 n} by
      ext; simp [V]]
    exact MeasurableSet.iInter (checkLayer_measurable hL)
  unfold CA
  simp only [large_iff]
  apply ca_all
  have hm : Measurable (fun p : (B × Layers) × B => (p.1.1,p.1.2,p.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  exact (hv.compl.preimage hm).analyticSet

#print axioms large_ca
end InvariantsUniversality.DoubleLarge
