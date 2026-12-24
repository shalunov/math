import IUPrintedFieldcutOrdinalExactStock
import IUPrintedFieldcutRoleReadoutStock

open Set Function Ordinal Order MeasureTheory
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.MarkedTable

noncomputable section
universe u f v w y k z

theorem fieldcutPull_measurable {X : Type f} {Z : Type z} [MeasurableSpace X] [MeasurableSpace Z]
    (A : X→Set FairTape) (mA : MeasurableSet {p : X×FairTape | p.2∈A p.1})
    (g : Z→X) (mg : Measurable g) :
    MeasurableSet {p : Z×FairTape | p.2∈A (g p.1)} :=
  mA.preimage ((mg.comp measurable_fst).prodMk measurable_snd)

section Transfer
variable {X : Type f} {Z : Type z} [MeasurableSpace X] [MeasurableSpace Z] [StandardBorelSpace Z]
  (E : Setoid X) (A : X→Set FairTape) (mA : MeasurableSet {p : X×FairTape | p.2∈A p.1})
  (g : Z→X) (mg : Measurable g)
  {K : Type v} [Countable K] {e : ℕ→K} {he : Surjective e}
  {S : Type w} {arity : S→ℕ} {ops : ∀ s,(Fin (arity s)→K)→K}
  {n m : ℕ} (a b : Fin n→K) (c d : Fin m→K) (t : FieldcutTerm arity (Fin n⊕Fin m))

/-- No surrogate comparison premise: the host's actual operation
term sees the original masks, and a Borel embedding yields zero
physical error without any modification of an individual mark. -/
theorem fieldcut_good_of_invariant_embedding
    (h₀ : t.eval ops (Sum.elim a c)=t.eval ops (Sum.elim a d))
    (h₁ : t.eval ops (Sum.elim b c)≠t.eval ops (Sum.elim b d))
    {W : Type k}
    (B : FieldcutEmbedding (A∘g) (fieldcutPull_measurable A mA g mg) e he arity ops W)
    (hinv : B.Invar (fun x y=>E.r (g x) (g y))) :
    FieldcutMarkGood.{z,f,k} E A g := by
  let := B.ms
  let _ := B.std
  let R := fieldcutRoleComparison B t
  let L := fieldcutRoleLabels B a b c d
  refine ⟨FieldcutRoleLabels W n m,inferInstance,inferInstance,R,L,measurable_fieldcutRoleComparison B t,
    measurable_fieldcutRoleLabels B a b c d,fun side x y h=>Filter.Eventually.of_forall
      (fun p=>B.fieldcutRoleLabels_eq a b c d hinv side h p),?_⟩
  intro x
  have empty : endExact_mark_error (fun z=>A (g z)) R L x=∅ := by
    ext p
    have h := fieldcutRoleComparison_exact B a b c d t h₀ h₁ x p
    change (¬ (xorDifference p∈A (g x) ↔ (L false (x,p.1),L true (x,p.2))∈R)) ↔ p∈∅
    exact ⟨fun hn=>False.elim (hn h),fun hf=>False.elim hf⟩
  refine (iSup_le fun q=>?_).trans_lt (ENNReal.div_pos one_ne_zero ENNReal.ofNat_ne_top)
  simp only [empty,measure_empty,le_refl]

end Transfer

def FieldcutInvariantEmbeddingGood {X : Type f} {Z : Type z}
    [MeasurableSpace X] [MeasurableSpace Z] [StandardBorelSpace Z]
    (E : Setoid X) (A : X→Set FairTape) (mA : MeasurableSet {p : X×FairTape | p.2∈A p.1})
    (g : Z→X) (mg : Measurable g)
    {K : Type v} [Countable K] (e : ℕ→K) (he : Surjective e)
    {S : Type w} (arity : S→ℕ) (ops : ∀ s,(Fin (arity s)→K)→K) : Prop :=
  ∃ (W : Type v) (B : FieldcutEmbedding (A∘g) (fieldcutPull_measurable A mA g mg) e he arity ops W),
    B.Invar (fun x y=>E.r (g x) (g y))

set_option maxHeartbeats 1800000 in
/-- Corollary 16.2.9, all three printed clauses: unconditional joint
field embedding, exact same-embedding copy criterion, and the unchanged
criterion for the two actual marks at strict worst Haar error 1/2. -/
theorem printed_invariant_embeddings_on_a_copy_16_2_9
    {a b : Ordinal.{u}} (hc : Countable (Iio a)) (hb₀ : 0<b) (hb : b≤a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {Y : Type y} [MeasurableSpace Y] [StandardBorelSpace Y]
    (E : Setoid X) (H : Setoid Y) (hH : AnalyticBorelGraph H.r)
    (hE : Chapter1.Reduces (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel E.r ∧
      Chapter1.Reduces E.r (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel)
    {K : Type v} [Countable K] (e : ℕ→K) (he : Surjective e)
    {S : Type w} (arity : S→ℕ) (ops : ∀ s,(Fin (arity s)→K)→K)
    {n m : ℕ} (a₀ a₁ : Fin n→K) (c d : Fin m→K) (t : FieldcutTerm arity (Fin n⊕Fin m))
    (h₀ : t.eval ops (Sum.elim a₀ c)=t.eval ops (Sum.elim a₀ d))
    (h₁ : t.eval ops (Sum.elim a₁ c)≠t.eval ops (Sum.elim a₁ d)) :
    let hcB := countableOrdinalDown hc hb
    let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule
    let _ : Countable (Rank b) := hcB
    let _ : StandardBorelSpace (Diagram D) := diagramStandard D
    let Cut := ¬ Chapter1.Reduces (FS (instantiatedPrintedIntervalTheorem a hc).L (badCutThreshold a b)).rel H.r
    (∀ F : FieldcutEventFamily E H, ∃ W : Type (max f v),
      Nonempty (FieldcutEmbedding F.event F.joint_event e he arity ops W)) ∧
    (Cut ↔ ∀ F : FieldcutEventFamily E H, ∃ (g : Diagram D→X) (mg : Measurable g),
      (∀ x y,Prefix D b x y ↔ E.r (g x) (g y)) ∧
      FieldcutInvariantEmbeddingGood E F.event F.joint_event g mg e he arity ops) ∧
    (Cut ↔ ∀ F : FieldcutEventFamily E H, ∃ g : Diagram D→X,Measurable g ∧
      (∀ x y,Prefix D b x y ↔ E.r (g x) (g y)) ∧ FieldcutMarkGood.{u+1,f,v} E F.event g) := by
  let hcB := countableOrdinalDown hc hb
  let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule
  let _ : Countable (Rank b) := hcB
  let _ : StandardBorelSpace (Diagram D) := diagramStandard D
  let Cut := ¬ Chapter1.Reduces (FS (instantiatedPrintedIntervalTheorem a hc).L (badCutThreshold a b)).rel H.r
  have pos : Cut → ∀ F : FieldcutEventFamily E H, ∃ (g : Diagram D→X) (mg : Measurable g),
      (∀ x y,Prefix D b x y ↔ E.r (g x) (g y)) ∧
      FieldcutInvariantEmbeddingGood E F.event F.joint_event g mg e he arity ops := by
    intro h F
    obtain ⟨center,g,mg,rel,eq⟩ := fieldcut_constant_event_copy hc hb₀ hb E H hE hH h F
    let x₀ : Diagram D := fun r n=>distinctEntry (D.shape r) n
    let U := F.event∘g
    have mU := fieldcutPull_measurable F.event F.joint_event g mg
    have hConst : ∀ z,U z=U x₀ := fun z=>(eq z).trans (eq x₀).symm
    refine ⟨g,mg,rel,EventPartitionFiber U mU e x₀,
      fieldcut_constant_embedding U mU e he arity ops x₀ hConst,
      fieldcut_constant_embedding_invar U mU e he arity ops x₀ hConst _⟩
  have lift :
      (∀ F : FieldcutEventFamily E H, ∃ (g : Diagram D→X) (mg : Measurable g),
        (∀ x y,Prefix D b x y ↔ E.r (g x) (g y)) ∧
        FieldcutInvariantEmbeddingGood E F.event F.joint_event g mg e he arity ops) →
      ∀ F : FieldcutEventFamily E H, ∃ g : Diagram D→X,Measurable g ∧
        (∀ x y,Prefix D b x y ↔ E.r (g x) (g y)) ∧ FieldcutMarkGood.{u+1,f,v} E F.event g := by
    intro A F
    obtain ⟨g,mg,rel,W,B,hinv⟩ := A F
    exact ⟨g,mg,rel,fieldcut_good_of_invariant_embedding E F.event F.joint_event g mg
      a₀ a₁ c d t h₀ h₁ B hinv⟩
  have neg :
      (∀ F : FieldcutEventFamily E H, ∃ g : Diagram D→X,Measurable g ∧
        (∀ x y,Prefix D b x y ↔ E.r (g x) (g y)) ∧ FieldcutMarkGood.{u+1,f,v} E F.event g) → Cut := by
    intro good h
    obtain ⟨F,hNo⟩ := fieldcut_sharp_event_no_mark_copy hc hb₀ hb E H hE h
    exact hNo (good F)
  exact ⟨fun F=>fieldcut_joint_total_embedding F.event F.joint_event e he arity ops,
    ⟨pos,fun A=>neg (lift A)⟩,⟨fun h=>lift (pos h),neg⟩⟩

#print axioms fieldcut_good_of_invariant_embedding
#print axioms printed_invariant_embeddings_on_a_copy_16_2_9

end
end InvariantsUniversality.Chapter18
