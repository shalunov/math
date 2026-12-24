import IUPrintedBorelHostGuestEncodingStock
import IUPrintedBorelHostNativeLowerStock

open Set Function MeasureTheory MeasurableSpace
open scoped Classical
namespace InvariantsUniversality.MarkedTable
open InvariantsUniversality.Transport.SimultaneousImprovement

noncomputable section
universe u v w k l

/-- The interaction witness is purely algebraic, with no Borel hypothesis. -/
structure HostAlgebraWitness {S : Type w} {arity : S→ℕ} (T : HostHornTheory arity) where
  carrier : Type u
  op : ∀ s,(Fin (arity s)→carrier)→carrier
  model : HostHornModels T op
  zero : carrier
  op_zero : ∀ s,op s (fun _=>zero)=zero

section Witness
variable {S : Type w} [Countable S] {arity : S→ℕ} (T : HostHornTheory arity)
  (P : HostAlgebraWitness.{u,w} T) {n m : ℕ} (a b : Fin n→P.carrier) (c d : Fin m→P.carrier)

abbrev HostWitnessSeeds (n m : ℕ) := Unit ⊕ ((Fin n ⊕ Fin n) ⊕ (Fin m ⊕ Fin m))

def hostWitnessSeed : HostWitnessSeeds n m→P.carrier :=
  Sum.elim (fun _=>P.zero) (Sum.elim (Sum.elim a b) (Sum.elim c d))

def hostWitnessGenerated : Set P.carrier :=
  range (fun t : FieldcutTerm arity (HostWitnessSeeds n m)=>
    t.eval P.op (hostWitnessSeed T P a b c d))

instance hostWitnessGenerated_countable : Countable (hostWitnessGenerated T P a b c d) := by
  let _ : Countable (FieldcutTerm arity (HostWitnessSeeds n m)) := fieldcutTerm_countable arity _
  exact countable_range _

def hostWitnessPart (i : HostWitnessSeeds n m) : hostWitnessGenerated T P a b c d :=
  ⟨hostWitnessSeed T P a b c d i,⟨.var i,rfl⟩⟩

omit [Countable S] in
theorem hostWitnessGenerated_closed (s : S)
    (x : Fin (arity s)→hostWitnessGenerated T P a b c d) :
    P.op s (fun i=>(x i).val)∈hostWitnessGenerated T P a b c d := by
  have h (i : Fin (arity s)) := (x i).property
  choose t ht using h
  exact ⟨.apply s t,congrArg (P.op s) (funext ht)⟩

def hostWitnessGeneratedOps (s : S) (x : Fin (arity s)→hostWitnessGenerated T P a b c d) :
    hostWitnessGenerated T P a b c d :=
  ⟨P.op s (fun i=>(x i).val),hostWitnessGenerated_closed T P a b c d s x⟩

omit [Countable S] in
theorem hostWitnessGenerated_model : HostHornModels T (hostWitnessGeneratedOps T P a b c d) :=
  hostHornModels_of_dependentPower (Z:=Unit) (K:=fun _=>P.carrier) T _ (fun _=>P.op)
    (fun x _=>x.val) (fun _ _ h=>Subtype.ext (congrFun h ())) (fun _ _ _=>rfl) (fun _=>P.model)

def hostWitnessGeneratedBorel : NativeBorelModel.{u,w} T where
  carrier := hostWitnessGenerated T P a b c d
  ms := ⊤
  std := by
    let _ : MeasurableSpace (hostWitnessGenerated T P a b c d) := ⊤
    let _ : MeasurableSingletonClass (hostWitnessGenerated T P a b c d) := ⟨fun _=>trivial⟩
    exact inferInstance
  op := hostWitnessGeneratedOps T P a b c d
  measurable_op := fun _=>by
    let _ : MeasurableSpace (hostWitnessGenerated T P a b c d) := ⊤
    let _ : MeasurableSingletonClass (hostWitnessGenerated T P a b c d) := ⟨fun _=>trivial⟩
    exact measurable_of_countable _
  model := hostWitnessGenerated_model T P a b c d
  zero := hostWitnessPart T P a b c d (.inl ())
  op_zero := fun s=>Subtype.ext (P.op_zero s)

omit [Countable S] in
theorem hostWitnessGenerated_term {V : Type k} (t : FieldcutTerm arity V)
    (x : V→hostWitnessGenerated T P a b c d) :
    (t.eval (hostWitnessGeneratedOps T P a b c d) x).val=t.eval P.op (Subtype.val∘x) :=
  t.eval_hom Subtype.val (hostWitnessGeneratedOps T P a b c d) P.op (fun _ _=>rfl) x

end Witness

section Power
variable {S : Type w} {arity : S→ℕ} (T : HostHornTheory arity)
  {K : Type v} [Countable K] (e : ℕ→K) (he : Surjective e)
  (ops : ∀ s,(Fin (arity s)→K)→K) (hmodel : HostHornModels T ops)
  (z₀ : K) (h₀ : ∀ s,ops s (fun _=>z₀)=z₀)
  {A : Set FairTape} (mA : MeasurableSet A)

abbrev hostNativePower_ops (s : S) (p : Fin (arity s)→HostNativePower mA e) :
    HostNativePower mA e :=
  partitionOperation (eventCodeOps _ (hostEventConstant_measurable mA))
    (eventCodeSemantics _ (hostEventConstant_measurable mA)) e he (ops s) () p

def hostNativePower_model : NativeBorelModel.{v,w} T := by
  let V := eventCodeOps (HostEventConstant A) (hostEventConstant_measurable mA)
  let R := eventCodeSemantics (HostEventConstant A) (hostEventConstant_measurable mA)
  let p₀ := eventMask (HostEventConstant A) (hostEventConstant_measurable mA) e he z₀ z₀ () BooleanMaskCode.zero
  let H := hostNativePower_ops e he ops mA
  have r₀ (x : Point MarkedCantor MarkedCantor) : partitionRead V R e () p₀ x=z₀ := by
    have h := eventMask_read (HostEventConstant A) (hostEventConstant_measurable mA)
      e he z₀ z₀ () BooleanMaskCode.zero x
    exact h.trans (ite_self _)
  refine {
    carrier := HostNativePower mA e
    ms := inferInstance
    std := standardBorel_partitionArrays V e ()
    op := H
    measurable_op := fun s=>partitionOperation_measurable V R e he (ops s) ()
    model := ?_
    zero := p₀
    op_zero := ?_ }
  · let _ : Nonempty (Point MarkedCantor MarkedCantor) := ⟨Sum.inl (fun _=>false)⟩
    exact hostHornModels_of_pointwiseEmbedding T H (fun s _=>ops s) (partitionRead V R e ())
      (partitionRead_injective V R e ()) (fun s p=>partitionOperation_read V R e he (ops s) () p)
      (fun _=>hmodel)
  · intro s
    apply partitionRead_injective V R e ()
    funext x
    change partitionRead V R e () (partitionOperation V R e he (ops s) () (fun _=>p₀)) x =
      partitionRead V R e () p₀ x
    rw [partitionOperation_read,r₀]
    exact h₀ s

end Power

#print axioms hostWitnessGenerated_model
#print axioms hostNativePower_model

end
end InvariantsUniversality.MarkedTable
