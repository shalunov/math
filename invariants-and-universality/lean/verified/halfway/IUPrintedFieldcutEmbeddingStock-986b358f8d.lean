import IUPrintedTaggedEventPowerStock
import IUPrintedMarkedEventFixedRolesAndIdentityExact

open Set Function
open scoped Classical
namespace InvariantsUniversality.MarkedTable
open InvariantsUniversality.Transport.SimultaneousImprovement

noncomputable section
universe u v w k j

/-- The actual finite terms over the supplied signature. A symbol
can be nullary, so the distinguished constants are included. -/
inductive FieldcutTerm {S : Type w} (arity : S→ℕ) (V : Type j) where
  | var : V→FieldcutTerm arity V
  | apply : (s : S)→(Fin (arity s)→FieldcutTerm arity V)→FieldcutTerm arity V

def FieldcutTerm.eval {S : Type w} {arity : S→ℕ} {V : Type j} {W : Type k}
    (op : ∀ s,(Fin (arity s)→W)→W) (args : V→W) : FieldcutTerm arity V→W
  | .var i => args i
  | .apply s t => op s (fun i=>(t i).eval op args)

theorem FieldcutTerm.eval_hom {S : Type w} {arity : S→ℕ} {V : Type j} {B : Type v} {C : Type k}
    (f : B→C) (p : ∀ s,(Fin (arity s)→B)→B) (q : ∀ s,(Fin (arity s)→C)→C)
    (hom : ∀ s b,f (p s b)=q s (f∘b)) (a : V→B) (t : FieldcutTerm arity V) :
    f (t.eval p a)=t.eval q (f∘a) := by
  induction t with
  | var => rfl
  | apply s t ih =>
    change f (p s (fun i=>(t i).eval p a))=q s (fun i=>(t i).eval q (f∘a))
    rw [hom]
    congr 1
    exact funext ih

theorem FieldcutTerm.eval_measurable {S : Type w} {arity : S→ℕ} {V : Type j} {W : Type k}
    {Z : Type u} [MeasurableSpace W] [MeasurableSpace Z]
    (p : ∀ s,(Fin (arity s)→W)→W) (mp : ∀ s,Measurable (p s))
    (a : Z→V→W) (ma : ∀ i,Measurable (fun z=>a z i)) (t : FieldcutTerm arity V) :
    Measurable (fun z=>t.eval p (a z)) := by
  induction t with
  | var i => exact ma i
  | apply s t ih => exact (mp s).comp (measurable_pi_iff.2 ih)

section Embeddings
variable {Z : Type u} [MeasurableSpace Z] [StandardBorelSpace Z]
  {K : Type v} [Countable K] (A : Z→Set FairTape)
  (mA : MeasurableSet {p : Z×FairTape | p.2∈A p.1}) (e : ℕ→K) (he : Surjective e)
  {S : Type w} (arity : S→ℕ) (ops : ∀ s,(Fin (arity s)→K)→K)

def fieldcutFiberIncl (z : Z) (p : EventPartitionFiber A mA e z) : EventPartitionField A mA e :=
  ⟨(z,p.val),p.property⟩

/-- One jointly Borel embedding of the whole field into a single
Borel algebra in the original signature, injective on every fiber. -/
structure FieldcutEmbedding (W : Type k) where
  ms : MeasurableSpace W
  std : @StandardBorelSpace W ms
  operation : ∀ s,(Fin (arity s)→W)→W
  measurable_operation : letI := ms; ∀ s,Measurable (operation s)
  image : EventPartitionField A mA e→W
  measurable_image : @Measurable _ _ _ ms image
  fiber_injective : ∀ z,Injective (fun p=>image (fieldcutFiberIncl A mA e z p))
  preserves : ∀ z s (p : Fin (arity s)→EventPartitionFiber A mA e z),
    image (fieldcutFiberIncl A mA e z
      (partitionOperation (eventCodeOps A mA) (eventCodeSemantics A mA) e he (ops s) z p)) =
      operation s (fun i=>image (fieldcutFiberIncl A mA e z (p i)))

variable {A mA e he arity ops}

def FieldcutEmbedding.Invar {W : Type k} (B : FieldcutEmbedding A mA e he arity ops W)
    (P : Z→Z→Prop) : Prop :=
  ∀ z z',P z z'→∀ (p : EventPartitionFiber A mA e z) (q : EventPartitionFiber A mA e z'),
    p.val=q.val→B.image (fieldcutFiberIncl A mA e z p)=B.image (fieldcutFiberIncl A mA e z' q)

theorem FieldcutEmbedding.term_hom {W : Type k} (B : FieldcutEmbedding A mA e he arity ops W)
    {V : Type j} [Fintype V] (t : FieldcutTerm arity V) (z : Z)
    (p : V→EventPartitionFiber A mA e z) :
    B.image (fieldcutFiberIncl A mA e z
      (partitionOperation (eventCodeOps A mA) (eventCodeSemantics A mA) e he
        (fun a=>t.eval ops a) z p)) =
      t.eval B.operation (fun i=>B.image (fieldcutFiberIncl A mA e z (p i))) := by
  let V₀ := eventCodeOps A mA
  let R₀ := eventCodeSemantics A mA
  let OP (s : S) := partitionOperation V₀ R₀ e he (ops s) z
  have hEval :
      partitionOperation V₀ R₀ e he (fun a=>t.eval ops a) z p=t.eval OP p := by
    apply partitionRead_injective V₀ R₀ e z
    funext x
    rw [partitionOperation_read]
    exact (t.eval_hom (fun q=>partitionRead V₀ R₀ e z q x) OP ops
      (fun s a=>partitionOperation_read V₀ R₀ e he (ops s) z a x) p).symm
  change B.image (fieldcutFiberIncl A mA e z (partitionOperation V₀ R₀ e he
    (fun a=>t.eval ops a) z p))= _
  rw [hEval]
  exact t.eval_hom (fun q=>B.image (fieldcutFiberIncl A mA e z q)) OP B.operation (B.preserves z) p

variable (A mA e he arity ops)

set_option maxHeartbeats 1100000 in
theorem fieldcut_joint_total_embedding :
    ∃ W : Type (max u v),Nonempty (FieldcutEmbedding A mA e he arity ops W) := by
  obtain ⟨o,mo⟩ := exists_measurable_linearOrder (MarkedEventTag Z)
  let := o
  let _ : StandardBorelSpace (MarkedEventTagMask Z) := standardBorel_canonicalCodes mo mo
  let V := taggedEventCodeOps mo A mA
  let R := taggedEventCodeSemantics mo A mA
  let W := TaggedEventPower mo A mA e
  refine ⟨W,⟨{
    ms := inferInstance
    std := standardBorel_taggedEventPower mo A mA e
    operation := fun s=>partitionOperation V R e he (ops s) ()
    measurable_operation := fun s=>partitionOperation_measurable V R e he (ops s) ()
    image := taggedEventFieldEmbed mo A mA e he
    measurable_image := measurable_taggedEventFieldEmbed mo A mA e he
    fiber_injective := taggedEventEmbed_injective mo A mA e he
    preserves := fun z s=>taggedEventEmbed_preserves mo A mA e he (ops s) z
  }⟩⟩

def fieldcut_constant_embedding (center : Z) (const : ∀ z,A z=A center) :
    FieldcutEmbedding A mA e he arity ops (EventPartitionFiber A mA e center) where
  ms := inferInstance
  std := standardBorel_partitionArrays (eventCodeOps A mA) e center
  operation := fun s=>partitionOperation (eventCodeOps A mA) (eventCodeSemantics A mA) e he (ops s) center
  measurable_operation := fun s=>partitionOperation_measurable (eventCodeOps A mA) (eventCodeSemantics A mA) e he (ops s) center
  image := fun p=>eventFiber_reindexIdentity A mA (const p.val.1) e ⟨p.val.2,p.property⟩
  measurable_image :=
    (measurable_snd.comp (measurable_subtype_coe : Measurable (Subtype.val : EventPartitionField A mA e→_))).subtype_mk
  fiber_injective := fun z=>(eventFiber_reindexIdentity A mA (const z) e).injective
  preserves := fun z s p=>Subtype.ext (eventPartitionOperation_values_eq A mA (const z) e (ops s) (fun i=> (p i).val))

theorem fieldcut_constant_embedding_invar (center : Z) (const : ∀ z,A z=A center) (P : Z→Z→Prop) :
    (fieldcut_constant_embedding A mA e he arity ops center const).Invar P :=
  fun _ _ _ _ _ h=>Subtype.ext h

end Embeddings

#print axioms FieldcutEmbedding.term_hom
#print axioms fieldcut_joint_total_embedding
#print axioms fieldcut_constant_embedding_invar

end
end InvariantsUniversality.MarkedTable
