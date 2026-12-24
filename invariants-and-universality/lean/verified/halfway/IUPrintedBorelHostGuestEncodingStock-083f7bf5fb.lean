import IUPrintedBorelHostFactorsStock

open Set Function MeasureTheory MeasurableSpace Ordinal
open scoped Classical Topology
namespace InvariantsUniversality.MarkedTable
open InvariantsUniversality.Transport.SimultaneousImprovement

noncomputable section
universe u v w k

theorem HostHornClause.holds_image {S : Type w} {arity : S→ℕ} {X : Type u} {Y : Type v}
    {xOp : ∀ s,(Fin (arity s)→X)→X} {yOp : ∀ s,(Fin (arity s)→Y)→Y}
    (f : X→Y) (fi : Injective f) (hom : ∀ s p,f (xOp s p)=yOp s (f∘p))
    {n : ℕ} (c : HostHornClause arity n) {x : Fin n→X} (h : c.Holds xOp x) :
    c.Holds yOp (f∘x) := by
  intro prem
  have e (t : FieldcutTerm arity (Fin n)) := t.eval_hom f xOp yOp hom x
  have hPrem (p) (hp : p∈c.premise) : p.1.eval xOp x=p.2.eval xOp x :=
    fi ((e p.1).trans ((prem p hp).trans (e p.2).symm))
  have hc := h hPrem
  cases hc' : c.conclusion with
  | none => rw [hc'] at hc; exact hc
  | some q =>
    rw [hc'] at hc
    exact (e q.1).symm.trans ((congrArg f hc).trans (e q.2))

structure NativeBorelAlgebra {S : Type w} (arity : S→ℕ) where
  carrier : Type u
  ms : MeasurableSpace carrier
  std : @StandardBorelSpace carrier ms
  op : ∀ s,(Fin (arity s)→carrier)→carrier
  measurable_op : letI := ms; ∀ s,Measurable (op s)

structure NativeBorelModel {S : Type w} {arity : S→ℕ} (T : HostHornTheory arity)
    extends NativeBorelAlgebra.{u,w} arity where
  model : HostHornModels T toNativeBorelAlgebra.op
  zero : toNativeBorelAlgebra.carrier
  op_zero : ∀ s,toNativeBorelAlgebra.op s (fun _=>zero)=zero

def NativeBorelAlgebra.Embeds {S : Type w} {arity : S→ℕ}
    (P : NativeBorelAlgebra.{u,w} arity) (Q : NativeBorelAlgebra.{v,w} arity) : Prop :=
  ∃ f : P.carrier→Q.carrier,@Measurable _ _ P.ms Q.ms f ∧ Injective f ∧
    ∀ s p,f (P.op s p)=Q.op s (f∘p)

theorem NativeBorelAlgebra.Embeds.trans {S : Type w} {arity : S→ℕ}
    {P : NativeBorelAlgebra.{u,w} arity} {Q : NativeBorelAlgebra.{v,w} arity}
    {R : NativeBorelAlgebra.{k,w} arity} (hP : P.Embeds Q) (hQ : Q.Embeds R) : P.Embeds R := by
  obtain ⟨f,mf,fi,hf⟩ := hP
  obtain ⟨g,mg,gi,hg⟩ := hQ
  exact ⟨g∘f,mg.comp mf,gi.comp fi,fun s p=>by change g (f (P.op s p))=_; rw [hf,hg]; rfl⟩

section Encode
variable {S : Type w} [Countable S] {arity : S→ℕ} (T : HostHornTheory arity)

def hostNativeBankStructure (a : HostBorelStage) (p : HostAlgebraBankCode S)
    (valid : hostBorelBankValid arity T a p) : NativeBorelAlgebra.{0,w} arity where
  carrier := {x : FairTape | x∈hostBankDomain a p}
  ms := inferInstance
  std := ((hostBankDomain_joint (S:=S) a).preimage (measurable_const.prodMk measurable_id : Measurable (fun x : FairTape=>(p,x)))).standardBorel
  op := fun s x=>⟨hostBankOperation arity a p s (fun i=>(x i).val),valid.2.1 s _ (fun i=>(x i).property)⟩
  measurable_op := fun s=>((hostBankOperation_joint arity a s).comp
    (measurable_const.prodMk (measurable_pi_iff.2 fun i=>measurable_subtype_coe.comp (measurable_pi_apply i)))).subtype_mk

set_option maxHeartbeats 1800000 in
theorem hostNativeModel_into_bank (P : NativeBorelModel.{u,w} T) :
    ∃ (a : HostBorelStage) (p : HostAlgebraBankCode S) (hp : hostBorelBankValid arity T a p),
      P.toNativeBorelAlgebra.Embeds (hostNativeBankStructure T a p hp) := by
  let := P.ms
  let _ := P.std
  let _ : Nonempty P.carrier := ⟨P.zero⟩
  obtain ⟨e,me,ie⟩ := measurable_injection_nat_bool_of_countablySeparated P.carrier
  let E := me.measurableEmbedding ie
  let j := E.invFun
  have hj : LeftInverse j e := E.leftInverse_invFun
  have rr {x : FairTape} (h : x∈range e) : e (j x)=x := by
    obtain ⟨y,rfl⟩ := h
    rw [hj]
  let D := range e
  let ops (s : S) (x : Fin (arity s)→FairTape) := e (P.op s (fun i=>j (x i)))
  have mop (s : S) : Measurable (ops s) :=
    me.comp ((P.measurable_op s).comp (measurable_pi_iff.2 fun i=>E.measurable_invFun.comp (measurable_pi_apply i)))
  have hom (s) (x : Fin (arity s)→P.carrier) : e (P.op s x)=ops s (e∘x) := by
    change e (P.op s x)=e (P.op s (fun i=> j (e (x i))))
    exact congrArg (fun y=>e (P.op s y)) (funext fun i=>(hj (x i)).symm)
  obtain ⟨a,p,hD,hzero,hop⟩ := hostAlgebraBank_covers arity D E.measurableSet_range (e P.zero) ops mop
  have hp : hostBorelBankValid arity T a p := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [hD,hzero]
      exact mem_range_self _
    · intro s x _
      rw [hD,hop]
      exact mem_range_self _
    · intro s
      rw [hop,hzero]
      change ops s (e∘(fun _=>P.zero))=e P.zero
      rw [←hom s (fun _=>P.zero),P.op_zero]
    · intro c x hx
      have ex (i : Fin c.val.1) : e (j (x i))=x i := rr (show x i∈D from hD ▸ hx i)
      have ext : e∘(fun i=>j (x i))=x := funext ex
      have h := (c.val.2.holds_image e ie hom (P.model c (fun i=>j (x i))))
      rw [ext] at h
      rw [show hostBankOperation arity a p = ops from funext hop]
      exact h
  refine ⟨a,p,hp,fun x=>⟨e x,hD.symm ▸ (show e x∈D from mem_range_self x)⟩,me.subtype_mk,?_ ,?_⟩
  · intro x y h
    exact ie (congrArg Subtype.val h)
  · intro s x
    apply Subtype.ext
    change e (P.op s x)=hostBankOperation arity a p s (e∘x)
    rw [hop]
    exact hom s x

/-- Indexed by actual pairs of countable ordinals; a nonempty stratum
is pooled into its finite-support product. Empty strata use the
singleton subalgebra of the supplied witness. -/
def hostValidStratumSet (a b : HostBorelStage) : Set (HostAlgebraBankCode S) :=
  (hostBorelBankValid_strata arity T a).choose b

theorem hostValidStratum_measurable (a b : HostBorelStage) :
    MeasurableSet (hostValidStratumSet T a b) :=
  (hostBorelBankValid_strata arity T a).choose_spec.1 b

theorem hostValidStratum_valid (a b : HostBorelStage) :
    ∀ p∈hostValidStratumSet T a b,hostBorelBankValid arity T a p := by
  intro p hp
  change p∈{p | hostBorelBankValid arity T a p}
  rw [(hostBorelBankValid_strata arity T a).choose_spec.2]
  exact mem_iUnion.2 ⟨b,hp⟩

theorem hostValidStratum_covers (a : HostBorelStage) (p : HostAlgebraBankCode S)
    (hp : hostBorelBankValid arity T a p) : ∃ b,p∈hostValidStratumSet T a b := by
  change p∈{p | hostBorelBankValid arity T a p} at hp
  rw [(hostBorelBankValid_strata arity T a).choose_spec.2] at hp
  exact mem_iUnion.1 hp

end Encode

#print axioms hostNativeModel_into_bank
#print axioms hostValidStratum_covers

end
end InvariantsUniversality.MarkedTable
