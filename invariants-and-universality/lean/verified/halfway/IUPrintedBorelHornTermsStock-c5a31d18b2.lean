import IUPrintedFieldcutFinalExactStock

open Set Function
open scoped Classical
namespace InvariantsUniversality.MarkedTable

noncomputable section
universe u v w z

section Terms
variable {S : Type w} (arity : S→ℕ) (V : Type v)

def HostTermLayer : ℕ→Type (max v w)
  | 0 => ULift.{w} V
  | n+1 => V⊕Σ s : S,Fin (arity s)→HostTermLayer n

def hostTermLayer_read : (n : ℕ)→HostTermLayer arity V n→FieldcutTerm arity V
  | 0,p => .var p.down
  | _n+1,.inl p => .var p
  | n+1,.inr ⟨s,f⟩ => .apply s (fun i=>hostTermLayer_read n (f i))

def hostTermLayer_bump : (n : ℕ)→HostTermLayer arity V n→HostTermLayer arity V (n+1)
  | 0,p => .inl p.down
  | _n+1,.inl p => .inl p
  | n+1,.inr ⟨s,f⟩ => .inr ⟨s,fun i=>hostTermLayer_bump n (f i)⟩

theorem hostTermLayer_bump_read (n : ℕ) (p : HostTermLayer arity V n) :
    hostTermLayer_read arity V (n+1) (hostTermLayer_bump arity V n p)=
      hostTermLayer_read arity V n p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases p with
    | inl q => rfl
    | inr q =>
      obtain ⟨s,f⟩ := q
      exact congrArg (FieldcutTerm.apply s) (funext fun i=>ih (f i))

theorem hostTermLayer_promote {n m : ℕ} (h : n ≤ m) (p : HostTermLayer arity V n) :
    ∃ q, hostTermLayer_read arity V m q=hostTermLayer_read arity V n p := by
  induction h with
  | refl => exact ⟨p,rfl⟩
  | @step m _ ih =>
    obtain ⟨q,hq⟩ := ih
    exact ⟨hostTermLayer_bump arity V m q,(hostTermLayer_bump_read arity V m q).trans hq⟩

theorem hostTermLayer_covers (t : FieldcutTerm arity V) :
    ∃ (n : ℕ) (p : HostTermLayer arity V n),hostTermLayer_read arity V n p=t := by
  induction t with
  | var i => exact ⟨0,⟨i⟩,rfl⟩
  | apply s f ih =>
    choose n p hp using ih
    let N := Finset.univ.sup n
    have leN (i : Fin (arity s)) : n i ≤ N := Finset.le_sup (Finset.mem_univ _)
    choose q hq using fun i=>hostTermLayer_promote arity V (leN i) (p i)
    refine ⟨N+1,.inr ⟨s,q⟩,?_⟩
    exact congrArg (FieldcutTerm.apply s) (funext fun i=>(hq i).trans (hp i))

theorem hostTermLayer_countable [Countable S] [Countable V] (n : ℕ) :
    Countable (HostTermLayer arity V n) := by
  induction n with
  | zero => exact inferInstanceAs (Countable (ULift.{w} V))
  | succ n ih => exact inferInstanceAs (Countable (V⊕Σ s : S,Fin (arity s)→HostTermLayer arity V n))

theorem fieldcutTerm_countable [Countable S] [Countable V] : Countable (FieldcutTerm arity V) := by
  let _ (n : ℕ) : Countable (HostTermLayer arity V n) := hostTermLayer_countable arity V n
  exact Function.Surjective.countable (f:=fun p : Sigma (HostTermLayer arity V)=>
    hostTermLayer_read arity V p.1 p.2) (fun t=>by obtain ⟨n,p,h⟩ := hostTermLayer_covers arity V t; exact ⟨⟨n,p⟩,h⟩)

end Terms

structure HostHornClause {S : Type w} (arity : S→ℕ) (n : ℕ) where
  premise : List (FieldcutTerm arity (Fin n) × FieldcutTerm arity (Fin n))
  conclusion : Option (FieldcutTerm arity (Fin n) × FieldcutTerm arity (Fin n))

abbrev HostHornTheory {S : Type w} (arity : S→ℕ) := Set (Σ n : ℕ,HostHornClause arity n)

theorem hostHornClause_countable {S : Type w} [Countable S] (arity : S→ℕ) (n : ℕ) :
    Countable (HostHornClause arity n) := by
  let _ := fieldcutTerm_countable arity (Fin n)
  exact Function.Injective.countable (f:=fun c : HostHornClause arity n=>(c.premise,c.conclusion)) (by
    intro c d h
    cases c
    cases d
    exact congrArg₂ HostHornClause.mk (congrArg Prod.fst h) (congrArg Prod.snd h))

def HostHornClause.Holds {S : Type w} {arity : S→ℕ} {W : Type u}
    (op : ∀ s,(Fin (arity s)→W)→W) {n : ℕ} (c : HostHornClause arity n) (x : Fin n→W) : Prop :=
  (∀ p∈c.premise,p.1.eval op x=p.2.eval op x) →
    match c.conclusion with
    | none => False
    | some p => p.1.eval op x=p.2.eval op x

def HostHornModels {S : Type w} {arity : S→ℕ} {W : Type u}
    (T : HostHornTheory arity) (op : ∀ s,(Fin (arity s)→W)→W) : Prop :=
  ∀ (c : T) (p : Fin c.val.1→W),c.val.2.Holds op p

theorem hostTermEval_joint_measurable {S : Type w} {arity : S→ℕ} {W : Type u} {Y : Type z} {V : Type v}
    [MeasurableSpace W] [MeasurableSpace Y]
    (op : ∀ s,Y→(Fin (arity s)→W)→W)
    (mop : ∀ s,Measurable (fun p : Y×(Fin (arity s)→W)=>op s p.1 p.2))
    (x : Y→V→W) (mx : ∀ i,Measurable (fun y=>x y i)) (t : FieldcutTerm arity V) :
    Measurable (fun y=>t.eval (fun s=>op s y) (x y)) := by
  induction t with
  | var i => exact mx i
  | apply s p ih => exact (mop s).comp (measurable_id.prodMk (measurable_pi_iff.2 ih))

theorem hostHornHolds_joint_measurable {S : Type w} [Countable S] {arity : S→ℕ}
    {W : Type u} {Y : Type z} [MeasurableSpace W] [MeasurableEq W] [MeasurableSpace Y]
    (op : ∀ s,Y→(Fin (arity s)→W)→W)
    (mop : ∀ s,Measurable (fun p : Y×(Fin (arity s)→W)=>op s p.1 p.2))
    {n : ℕ} (c : HostHornClause arity n)
    (x : Y→Fin n→W) (mx : ∀ i,Measurable (fun y=>x y i)) :
    Measurable (fun y=>c.Holds (fun s=>op s y) (x y)) := by
  let _ := fieldcutTerm_countable arity (Fin n)
  have mEq (t u : FieldcutTerm arity (Fin n)) : Measurable (fun y=>t.eval (fun s=>op s y) (x y)=
      u.eval (fun s=>op s y) (x y)) :=
    (hostTermEval_joint_measurable op mop x mx t).eq (hostTermEval_joint_measurable op mop x mx u)
  unfold HostHornClause.Holds
  apply Measurable.imp
  · exact Measurable.forall fun p=>(measurable_const (a:=p∈c.premise)).imp (mEq p.1 p.2)
  · split
    next => exact measurable_const
    next p _ => exact mEq p.1 p.2

theorem hostHornModels_of_pointwiseEmbedding {S : Type w} {arity : S→ℕ} {W : Type u} {K : Type v}
    {Z : Type z} [Nonempty Z] (T : HostHornTheory arity)
    (op : ∀ s,(Fin (arity s)→W)→W) (ops : ∀ s,Z→(Fin (arity s)→K)→K)
    (e : W→Z→K) (he : Injective e)
    (comm : ∀ s x z,e (op s x) z=ops s z (fun i=>e (x i) z))
    (model : ∀ z,HostHornModels T (fun s=>ops s z)) :
    HostHornModels T op := by
  intro c x hx
  have hm (z : Z) := model z c (fun i=>e (x i) z)
  have h (z : Z) (t : FieldcutTerm arity (Fin c.val.1)) :
      e (t.eval op x) z=t.eval (fun s=>ops s z) (fun i=>e (x i) z) :=
    t.eval_hom (fun w=>e w z) op (fun s=>ops s z) (fun s p=>comm s p z) x
  have prem (z : Z) : ∀ p∈c.val.2.premise,p.1.eval (fun s=>ops s z) (fun i=>e (x i) z)=
      p.2.eval (fun s=>ops s z) (fun i=>e (x i) z) := by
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

#print axioms fieldcutTerm_countable
#print axioms hostHornHolds_joint_measurable
#print axioms hostHornModels_of_pointwiseEmbedding

end
end InvariantsUniversality.MarkedTable
