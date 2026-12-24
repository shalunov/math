import IUPrintedHostSupportReadStock

open Set Function MeasurableSpace
open scoped Classical
namespace InvariantsUniversality.MarkedTable

noncomputable section
universe u v w

/-- The actual field of algebras on Borel subcarriers of one parent
space, with its distinguished singleton subalgebra. -/
structure HostProductField (Z : Type u) (X : Type v) [MeasurableSpace Z] [MeasurableSpace X]
    {S : Type w} (arity : S→ℕ) where
  default : Z→X
  measurable_default : Measurable default
  valid : Z×X→Prop
  measurable_valid : Measurable valid
  default_valid : ∀ z,valid (z,default z)
  operation : ∀ s,Z→(Fin (arity s)→X)→X
  measurable_operation : ∀ s,Measurable (fun p : Z×(Fin (arity s)→X)=>operation s p.1 p.2)
  operation_valid : ∀ s z q,(∀ i,valid (z,q i))→valid (z,operation s z q)
  operation_default : ∀ s z,operation s z (fun _=>default z)=default z

section Product
variable {Z : Type u} {X : Type v} [MeasurableSpace Z] [MeasurableSpace X]
  [StandardBorelSpace Z] [StandardBorelSpace X] [LinearOrder Z]
  {S : Type w} {arity : S→ℕ} (F : HostProductField Z X arity)

def HostProductMember (p : HostSupportCode Z X) : Prop :=
  HostSupportValid F.default p ∧ ∀ i,F.valid (p.2 i)

abbrev HostFiniteProduct := {p : HostSupportCode Z X // HostProductMember F p}

omit [StandardBorelSpace Z] in
theorem hostProductMember_chart {Y : Type*} [MeasurableSpace Y]
    (mLt : Measurable fun p : Z×Z=>p.1<p.2) {n : ℕ}
    (p : Y→Fin n→Z×X) (mp : Measurable p) :
    Measurable (fun y=>HostProductMember F ⟨n,p y⟩) :=
  (hostSupportCode_valid_measurable F.measurable_default mLt mp).and
    (Measurable.forall fun i=>F.measurable_valid.comp ((measurable_pi_apply i).comp mp))

theorem hostFiniteProduct_standardBorel (mLt : Measurable fun p : Z×Z=>p.1<p.2) :
    StandardBorelSpace (HostFiniteProduct F) := by
  let _ : StandardBorelSpace (HostSupportCode Z X) := standardBorel_countable_sigma
  have m : Measurable (HostProductMember F) := (measurable_countable_sigma_iff _).2 fun _=>
    hostProductMember_chart F mLt _ measurable_id
  exact m.setOf.standardBorel

def hostFiniteProduct_eval (p : HostFiniteProduct F) (z : Z) : X :=
  hostSupportRead F.default p.val z

omit [StandardBorelSpace Z] [StandardBorelSpace X] in
theorem hostFiniteProduct_eval_valid (p : HostFiniteProduct F) (z : Z) :
    F.valid (z,hostFiniteProduct_eval F p z) := by
  unfold hostFiniteProduct_eval
  by_cases h : ∃ i,(p.val.2 i).1=z
  · obtain ⟨i,hi⟩ := h
    rw [hostSupportRead_slot F.default p.property.1 i hi,←hi]
    exact p.property.2 i
  · rw [hostSupportRead_noSlot F.default (p:=p.val) (z:=z) (fun i hi=>h ⟨i,hi⟩)]
    exact F.default_valid z

omit [StandardBorelSpace Z] [StandardBorelSpace X] in
theorem hostFiniteProduct_eval_injective : Injective (hostFiniteProduct_eval F) := by
  intro p q h
  exact Subtype.ext (hostSupportRead_inj F.default p.property.1 q.property.1 h)

def hostFiniteProductValue (s : S) (p : Fin (arity s)→HostFiniteProduct F) (z : Z) : X :=
  F.operation s z (fun i=>hostFiniteProduct_eval F (p i) z)

abbrev HostProductKeys {s : S} (p : Fin (arity s)→HostFiniteProduct F) :=
  Σ i : Fin (arity s),Fin (p i).val.1

def hostProductRaw {s : S} (p : Fin (arity s)→HostFiniteProduct F) (i : HostProductKeys F p) : Z×X :=
  let z := ((p i.1).val.2 i.2).1
  (z,hostFiniteProductValue F s p z)

omit [StandardBorelSpace Z] [StandardBorelSpace X] in
theorem hostProductRaw_agree {s : S} (p : Fin (arity s)→HostFiniteProduct F)
    (i j : HostProductKeys F p) (h : (hostProductRaw F p i).1=(hostProductRaw F p j).1) :
    (hostProductRaw F p i).2=(hostProductRaw F p j).2 :=
  congrArg (hostFiniteProductValue F s p) h

def hostFiniteProduct_op (s : S) (p : Fin (arity s)→HostFiniteProduct F) : HostFiniteProduct F := by
  let g := hostProductRaw F p
  let h := hostProductRaw_agree F p
  let c := hostSupportNormalize F.default g h
  have H := hostSupportNormalize_spec F.default g h
  refine ⟨c,H.1,fun i=>?_⟩
  obtain ⟨j,hj,_⟩ := H.2 ▸ (show c.2 i∈range c.2 from mem_range_self i)
  rw [←hj]
  exact F.operation_valid s _ _ (fun i=>hostFiniteProduct_eval_valid F (p i) _)

omit [StandardBorelSpace Z] [StandardBorelSpace X] in
theorem hostFiniteProduct_op_eval (s : S) (p : Fin (arity s)→HostFiniteProduct F) (z : Z) :
    hostFiniteProduct_eval F (hostFiniteProduct_op F s p) z=hostFiniteProductValue F s p z := by
  apply congrFun (hostSupportNormalize_read F.default (hostProductRaw F p) (hostProductRaw_agree F p)
    (hostFiniteProductValue F s p) (fun _=>rfl) ?_) z
  intro y outside
  have hd (i : Fin (arity s)) : hostFiniteProduct_eval F (p i) y=F.default y :=
    hostSupportRead_noSlot F.default (p:=(p i).val) (z:=y) (fun j=>outside ⟨i,j⟩)
  change F.operation s y (fun i=>hostFiniteProduct_eval F (p i) y)=F.default y
  rw [show (fun i=>hostFiniteProduct_eval F (p i) y)=(fun _=>F.default y) from funext hd]
  exact F.operation_default s y

abbrev HostProductChart {s : S} (N : Fin (arity s)→ℕ) :=
  {p : (∀ i,Fin (N i)→Z×X) // ∀ i,HostProductMember F ⟨N i,p i⟩}

def hostProductChartValues {s : S} (N : Fin (arity s)→ℕ)
    (p : HostProductChart F N) (i : Fin (arity s)) : HostFiniteProduct F :=
  ⟨⟨N i,p.val i⟩,p.property i⟩

set_option maxHeartbeats 1300000 in
theorem hostFiniteProduct_op_measurable
    (mlt : Measurable fun p : Z×Z=>p.1<p.2) (s : S) :
    Measurable (hostFiniteProduct_op F s) := by
  let _ : StandardBorelSpace (HostFiniteProduct F) := hostFiniteProduct_standardBorel F mlt
  let _ (N : Fin (arity s)→ℕ) : StandardBorelSpace (HostProductChart F N) :=
    (Measurable.forall fun i=>hostProductMember_chart F mlt _ (measurable_pi_apply i)).setOf.standardBorel
  let C (N : Fin (arity s)→ℕ) := hostProductChartValues F N
  have incl (N : Fin (arity s)→ℕ) : MeasurableEmbedding (C N) := by
    have nondep (i : Fin (arity s)) :
        Measurable (@Sigma.mk ℕ (fun n=>Fin n→Z×X) (N i)) := by
      intro s hs
      exact MeasurableSpace.measurableSet_iInf.1 hs (N i)
    have mc : Measurable (C N) := measurable_pi_iff.2 fun i=>
      ((nondep i).comp ((measurable_pi_apply i).comp measurable_subtype_coe)).subtype_mk
    apply mc.measurableEmbedding
    intro p q h
    apply Subtype.ext
    funext i
    change p.val i=q.val i
    have h' : (⟨N i,p.val i⟩ : HostSupportCode Z X)=⟨N i,q.val i⟩ := by
      exact congrArg (fun r : Fin (arity s)→HostFiniteProduct F=>(r i).val) h
    exact sigma_mk_injective h'
  have cover (p : Fin (arity s)→HostFiniteProduct F) : ∃ N,p∈range (C N) := by
    let N (i : Fin (arity s)) := (p i).val.1
    let q : HostProductChart F N := ⟨(fun i=>(p i).val.2),fun i=>(p i).property⟩
    exact ⟨N,q,funext fun i=>Subtype.ext rfl⟩
  apply measurable_of_chart_cover _ C incl _ cover
  intro N
  let J := Σ i : Fin (arity s),Fin (N i)
  have hKey (j : J) : Measurable (fun p : HostProductChart F N=>(p.val j.1 j.2).1) :=
    ((measurable_pi_apply j.2).comp ((measurable_pi_apply j.1).comp measurable_subtype_coe)).fst
  have hRead : Measurable (fun p : HostFiniteProduct F×Z=>hostFiniteProduct_eval F p.1 p.2) := by
    have m : Measurable ((Subtype.val : HostFiniteProduct F→HostSupportCode Z X)) := measurable_subtype_coe
    have bind : Measurable (fun p : HostFiniteProduct F×Z=>
        ((⟨p.1.val,p.1.property.1⟩ : {r : HostSupportCode Z X // HostSupportValid F.default r}),p.2)) :=
      ((m.comp measurable_fst).subtype_mk).prodMk measurable_snd
    exact (hostSupportRead_measurable F.default F.measurable_default mlt).comp bind
  have mRow (j : J) : Measurable (fun p : HostProductChart F N=>hostProductRaw F (C N p) j) :=
    (hKey j).prodMk ((F.measurable_operation s).comp ((hKey j).prodMk (measurable_pi_iff.2 fun i=>
      hRead.comp (((measurable_pi_apply i).comp (incl N).measurable).prodMk (hKey j)))))
  let row (p : HostProductChart F N) (j : J) := hostProductRaw F (C N p) j
  have agree (p : HostProductChart F N) (i j : J) :
      (row p i).1=(row p j).1→(row p i).2=(row p j).2 := hostProductRaw_agree F (C N p) i j
  exact (hostSupportNormalize_measurable F.measurable_default mlt row mRow agree).subtype_mk

def hostFiniteProduct_insert (z : Z) (x : {x : X // F.valid (z,x)}) : HostFiniteProduct F := by
  let g : Unit→Z×X := fun _=>(z,x.val)
  let h : ∀ i j,(g i).1=(g j).1→(g i).2=(g j).2 := fun _ _ _=>rfl
  let p := hostSupportNormalize F.default g h
  have hp := hostSupportNormalize_spec F.default g h
  refine ⟨p,hp.1,fun i=>?_⟩
  obtain ⟨j,hj,_⟩ := hp.2 ▸ (show p.2 i∈range p.2 from mem_range_self i)
  rw [←hj]
  exact x.property

omit [StandardBorelSpace Z] [StandardBorelSpace X] in
theorem hostFiniteProduct_insert_eval (z y : Z) (x : {x : X // F.valid (z,x)}) :
    hostFiniteProduct_eval F (hostFiniteProduct_insert F z x) y = if y=z then x.val else F.default y := by
  apply congrFun (hostSupportNormalize_read F.default (fun _ : Unit=>(z,x.val)) (fun _ _ _=>rfl)
    (fun y=>if y=z then x.val else F.default y) (fun _=>by simp) ?_) y
  intro t h
  exact ite_eq_right (fun he=>h () he.symm)

omit [StandardBorelSpace Z] [StandardBorelSpace X] in
theorem hostFiniteProduct_insert_injective (z : Z) : Injective (hostFiniteProduct_insert F z) := by
  intro x y h
  apply Subtype.ext
  have h' := congrArg (fun p=>hostFiniteProduct_eval F p z) h
  simpa only [hostFiniteProduct_insert_eval,ite_true] using h'

theorem hostFiniteProduct_insert_measurable (mlt : Measurable fun p : Z×Z=>p.1<p.2) (z : Z) :
    Measurable (hostFiniteProduct_insert F z) :=
  (hostSupportNormalize_measurable F.measurable_default mlt (fun (x : {x : X // F.valid (z,x)}) (_ : Unit)=>(z,x.val))
    (fun _=>measurable_const.prodMk measurable_subtype_coe) (fun _ _ _ _=>rfl)).subtype_mk

omit [StandardBorelSpace Z] [StandardBorelSpace X] in
theorem hostFiniteProduct_insert_hom (z : Z) (s : S) (x : Fin (arity s)→{x : X // F.valid (z,x)}) :
    hostFiniteProduct_insert F z
      ⟨F.operation s z (fun i=>(x i).val),F.operation_valid s z _ (fun i=>(x i).property)⟩ =
      hostFiniteProduct_op F s (fun i=>hostFiniteProduct_insert F z (x i)) := by
  apply hostFiniteProduct_eval_injective F
  funext y
  rw [hostFiniteProduct_insert_eval,hostFiniteProduct_op_eval]
  by_cases eq : y=z
  · subst y
    simp [hostFiniteProductValue,hostFiniteProduct_insert_eval]
  · simp [eq,hostFiniteProductValue,hostFiniteProduct_insert_eval,F.operation_default]

end Product

#print axioms hostFiniteProduct_standardBorel
#print axioms hostFiniteProduct_op_measurable
#print axioms hostFiniteProduct_insert_hom

end
end InvariantsUniversality.MarkedTable
