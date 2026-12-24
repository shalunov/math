import IUPrintedBorelHornValidityStock
import IUPrintedHostFiniteProductStock

open Set Function MeasureTheory TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.MarkedTable
open InvariantsUniversality.Transport.SimultaneousImprovement

noncomputable section
universe u v w z

theorem hostHornModels_of_dependentPower {S : Type w} {arity : S→ℕ} {W : Type u}
    {Z : Type z} [Nonempty Z] {K : Z→Type v} (T : HostHornTheory arity)
    (op : ∀ s,(Fin (arity s)→W)→W) (ops : ∀ z s,(Fin (arity s)→K z)→K z)
    (e : W→∀ z,K z) (he : Injective e)
    (comm : ∀ s x z,e (op s x) z=ops z s (fun i=>e (x i) z))
    (model : ∀ z,HostHornModels T (ops z)) :
    HostHornModels T op := by
  intro c x hx
  have hm (z : Z) := model z c (fun i=>e (x i) z)
  have h (z : Z) (t : FieldcutTerm arity (Fin c.val.1)) :
      e (t.eval op x) z=t.eval (ops z) (fun i=>e (x i) z) :=
    t.eval_hom (fun w=>e w z) op (ops z) (fun s p=>comm s p z) x
  have prem (z : Z) : ∀ p∈c.val.2.premise,p.1.eval (ops z) (fun i=>e (x i) z)=
      p.2.eval (ops z) (fun i=>e (x i) z) := by
    intro p hp
    rw [←h z,←h z,hx p hp]
  cases eC : c.val.2.conclusion with
  | none =>
    obtain ⟨z⟩ := ‹Nonempty Z›
    have hh := hm z (prem z)
    rw [eC] at hh
    exact hh
  | some p =>
    change p.1.eval op x=p.2.eval op x
    apply he
    funext z
    rw [h z,h z]
    have hh := hm z (prem z)
    rw [eC] at hh
    exact hh

section Factors
variable {S : Type w} [Countable S] (arity : S→ℕ) (T : HostHornTheory arity) (a : HostBorelStage)
  (B : Set (HostAlgebraBankCode S)) (mB : MeasurableSet B)
  (valid : ∀ p∈B,hostBorelBankValid arity T a p)

def hostValidBankField : HostProductField B FairTape arity where
  default := fun p=>p.val.2.1
  measurable_default := measurable_snd.fst.comp measurable_subtype_coe
  valid := fun p=>p.2∈hostBankDomain a p.1.val
  measurable_valid := (measurableSet_setOfPred.1 (hostBankDomain_joint (S:=S) a)).comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  default_valid := fun p=>(valid p.val p.property).1
  operation := fun s p x=>hostBankOperation arity a p.val s x
  measurable_operation := fun s=>(hostBankOperation_joint arity a s).comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  operation_valid := fun s p x h=>(valid p.val p.property).2.1 s x h
  operation_default := fun s p=>(valid p.val p.property).2.2.1 s

def hostValidBankFactorOp (p : B) (s : S)
    (x : Fin (arity s)→{x : FairTape | x∈hostBankDomain a p.val}) :
    {x : FairTape | x∈hostBankDomain a p.val} :=
  ⟨hostBankOperation arity a p.val s (fun i=>(x i).val),
    (valid p.val p.property).2.1 s _ (fun i=>(x i).property)⟩

omit [Countable S] in
theorem hostValidBankFactor_model (p : B) : HostHornModels T (hostValidBankFactorOp arity T a B valid p) := by
  intro c x h
  let o := hostValidBankFactorOp arity T a B valid p
  let r := hostBankOperation arity a p.val
  have read (t : FieldcutTerm arity (Fin c.val.1)) : (t.eval o x).val=t.eval r (fun i=>(x i).val) :=
    t.eval_hom Subtype.val o r (fun _ _=>rfl) x
  have raw := (valid p.val p.property).2.2.2 c (fun i=>(x i).val) (fun i=>(x i).property)
  have prem : ∀ q∈c.val.2.premise,q.1.eval r (fun i=>(x i).val)=q.2.eval r (fun i=>(x i).val) := by
    intro q hq
    exact (read q.1).symm.trans ((congrArg (fun p : {x : FairTape | x∈hostBankDomain a p.val}=>p.val)
      (h q hq)).trans (read q.2))
  have hraw := raw prem
  cases e : c.val.2.conclusion with
  | none => rw [e] at hraw; exact hraw
  | some q =>
    rw [e] at hraw
    exact Subtype.ext ((read q.1).trans (hraw.trans (read q.2).symm))

omit [Countable S] in
theorem hostValidBankFiniteProduct_model [Nonempty B] [LinearOrder B] :
    HostHornModels T (hostFiniteProduct_op (hostValidBankField arity T a B valid)) := by
  let F := hostValidBankField arity T a B valid
  let e (p : HostFiniteProduct F) (z : B) : {x : FairTape | x∈hostBankDomain a z.val} :=
    ⟨hostFiniteProduct_eval F p z,hostFiniteProduct_eval_valid F p z⟩
  have ie : Injective e := by
    intro x y h
    exact hostFiniteProduct_eval_injective F (funext fun z=>
      congrArg (fun p : ∀ z : B,{x : FairTape | x∈hostBankDomain a z.val} => (p z).val) h)
  exact hostHornModels_of_dependentPower T (hostFiniteProduct_op F) (hostValidBankFactorOp arity T a B valid) e ie
    (fun s x z=>Subtype.ext (hostFiniteProduct_op_eval F s x z))
    (hostValidBankFactor_model arity T a B valid)

end Factors

#print axioms hostValidBankFactor_model
#print axioms hostValidBankFiniteProduct_model

end
end InvariantsUniversality.MarkedTable
