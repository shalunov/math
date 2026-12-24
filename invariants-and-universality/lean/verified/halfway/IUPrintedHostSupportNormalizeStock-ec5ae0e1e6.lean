import IUPrintedFieldcutFinalExactStock

open Set Function MeasurableSpace
open scoped Classical
namespace InvariantsUniversality.MarkedTable

noncomputable section
universe u v w

abbrev HostSupportCode (Z : Type u) (X : Type v) := Σ n : ℕ,Fin n→Z×X

def HostSupportValid {Z : Type u} {X : Type v} [LinearOrder Z] (d : Z→X) (p : HostSupportCode Z X) : Prop :=
  StrictMono (fun i=>(p.2 i).1) ∧ ∀ i,(p.2 i).2≠d (p.2 i).1

theorem hostSupportCode_ext {Z : Type u} {X : Type v} [LinearOrder Z] (d : Z→X)
    (p q : HostSupportCode Z X) (hp : HostSupportValid d p) (hq : HostSupportValid d q)
    (eq : range p.2=range q.2) : p=q := by
  obtain ⟨n,p⟩ := p
  obtain ⟨m,q⟩ := q
  have hp' : StrictMono (fun i=>(p i).1) := hp.1
  have hq' : StrictMono (fun i=>(q i).1) := hq.1
  have p' : Injective p := fun _ _ h=>hp'.injective (congrArg Prod.fst h)
  have q' : Injective q := fun _ _ h=>hq'.injective (congrArg Prod.fst h)
  have fin : Finset.univ.image p=Finset.univ.image q := by
    ext x
    have h := Set.ext_iff.mp eq x
    simpa only [Finset.mem_image,Finset.mem_univ,true_and,mem_range] using h
  have n_eq : n=m := by
    simpa [Finset.card_image_of_injective _ p',Finset.card_image_of_injective _ q'] using congrArg Finset.card fin
  subst m
  have key_eq : (fun i=>(p i).1)=(fun i=>(q i).1) := by
    apply (hp'.range_inj_of_wellFoundedLT hq').1
    calc
      range (fun i=>(p i).1) = Prod.fst '' range p := range_comp Prod.fst p
      _ = Prod.fst '' range q := congrArg (Prod.fst '' ·) eq
      _ = range (fun i=>(q i).1) := (range_comp Prod.fst q).symm
  congr 1
  funext i
  obtain ⟨j,hj⟩ := eq ▸ mem_range_self i
  have eqi := hq'.injective ((congrArg Prod.fst hj).trans (congrFun key_eq i))
  exact eqi ▸ hj.symm

section Normalize
variable {Z : Type u} {X : Type v} [LinearOrder Z] (d : Z→X)
  {J : Type w} [Fintype J]

theorem hostSupport_normal_exists (g : J→Z×X) (hf : ∀ i j,(g i).1=(g j).1→(g i).2=(g j).2) :
    ∃ p : HostSupportCode Z X,HostSupportValid d p ∧
      range p.2 = {x | ∃ i,g i=x ∧ x.2≠d x.1} := by
  let T := (Finset.univ.filter (fun i : J=>(g i).2≠d (g i).1)).image (fun i=>(g i).1)
  let e := T.orderIsoOfFin rfl
  have rep (z : ↥T) : ∃ i,(g i).1=z.val ∧ (g i).2≠d (g i).1 := by
    obtain ⟨i,hi,he⟩ := Finset.mem_image.1 z.property
    exact ⟨i,he,(Finset.mem_filter.1 hi).2⟩
  choose u hu using rep
  let p : Fin T.card→Z×X := fun i=>g (u (e i))
  refine ⟨⟨T.card,p⟩,⟨fun i j h=>?_,fun i=>(hu (e i)).2⟩,?_⟩
  · change (g (u (e i))).1<(g (u (e j))).1
    rw [(hu (e i)).1,(hu (e j)).1]
    exact e.strictMono h
  · ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨u (e i),rfl,(hu (e i)).2⟩
    · rintro ⟨i,rfl,hi⟩
      let h : (g i).1∈T := Finset.mem_image.2 ⟨i,Finset.mem_filter.2 ⟨Finset.mem_univ _,hi⟩,rfl⟩
      let j := e.symm ⟨(g i).1,h⟩
      have eq : (g (u (e j))).1=(g i).1 := ((hu (e j)).1).trans (congrArg Subtype.val (e.apply_symm_apply _))
      exact ⟨j,Prod.ext eq (hf _ _ eq)⟩

def hostSupportNormalize (g : J→Z×X) (hf : ∀ i j,(g i).1=(g j).1→(g i).2=(g j).2) :
    HostSupportCode Z X := (hostSupport_normal_exists d g hf).choose

theorem hostSupportNormalize_spec (g : J→Z×X) (hf : ∀ i j,(g i).1=(g j).1→(g i).2=(g j).2) :
    HostSupportValid d (hostSupportNormalize d g hf) ∧
      range (hostSupportNormalize d g hf).2 = {x | ∃ i,g i=x ∧ x.2≠d x.1} :=
  (hostSupport_normal_exists d g hf).choose_spec

abbrev HostSupportChoice (J : Type w) := Σ n : ℕ,Fin n→J

def hostSupportCandidate (p : HostSupportChoice J) (g : J→Z×X) : HostSupportCode Z X :=
  ⟨p.1,g∘p.2⟩

theorem hostSupportNormalize_candidate (g : J→Z×X) (hf : ∀ i j,(g i).1=(g j).1→(g i).2=(g j).2)
    (p : HostSupportChoice J) :
    hostSupportNormalize d g hf=hostSupportCandidate p g ↔
      HostSupportValid d (hostSupportCandidate p g) ∧
      ∀ i,(g i).2≠d (g i).1→∃ j,g (p.2 j)=g i := by
  constructor
  · intro ep
    have h0 := hostSupportNormalize_spec d g hf
    refine ⟨ep ▸ h0.1,fun i hi=>?_⟩
    have hx : g i ∈ range (hostSupportNormalize d g hf).2 :=
      h0.2.symm ▸ (show g i∈{x | ∃ i,g i=x ∧ x.2≠d x.1} from ⟨i,rfl,hi⟩)
    have hx' : g i ∈ range (hostSupportCandidate p g).2 := by rw [←ep]; exact hx
    exact hx'
  · rintro ⟨ok,cover⟩
    apply hostSupportCode_ext d _ _ (hostSupportNormalize_spec d g hf).1 ok
    rw [(hostSupportNormalize_spec d g hf).2]
    ext x
    constructor
    · rintro ⟨i,rfl,hi⟩
      exact cover i hi
    · rintro ⟨j,rfl⟩
      exact ⟨p.2 j,rfl,ok.2 j⟩

theorem hostSupportNormalize_someCandidate (g : J→Z×X) (hf : ∀ i j,(g i).1=(g j).1→(g i).2=(g j).2) :
    ∃ p : HostSupportChoice J,hostSupportNormalize d g hf=hostSupportCandidate p g := by
  let P := hostSupportNormalize d g hf
  have h (i : Fin P.1) : ∃ j,g j=P.2 i := by
    obtain ⟨j,he,_⟩ := (hostSupportNormalize_spec d g hf).2 ▸ mem_range_self i
    exact ⟨j,he⟩
  choose p hp using h
  exact ⟨⟨P.1,p⟩,Sigma.ext rfl (heq_of_eq (funext fun i=>(hp i).symm))⟩

end Normalize

section Borel
variable {Z : Type u} {X : Type v} [MeasurableSpace Z] [MeasurableSpace X]
  [StandardBorelSpace Z] [StandardBorelSpace X] [LinearOrder Z] {d : Z→X}

omit [StandardBorelSpace Z] in
theorem hostSupportCode_valid_measurable {Y : Type w} [MeasurableSpace Y]
    (md : Measurable d) (mLt : Measurable fun p : Z×Z=>p.1<p.2)
    {n : ℕ} {p : Y→Fin n→Z×X} (mp : Measurable p) :
    Measurable (fun y=>HostSupportValid d (⟨n,p y⟩ : HostSupportCode Z X)) := by
  change Measurable fun y=>(∀ i j : Fin n,i<j→(p y i).1<(p y j).1) ∧
    (∀ i,(p y i).2≠d (p y i).1)
  have mh (i : Fin n) := (measurable_pi_apply i).comp mp
  exact (Measurable.forall fun i=>Measurable.forall fun j=>
    (measurable_const (a:=i<j)).imp (mLt.comp ((mh i).fst.prodMk (mh j).fst))).and
    (Measurable.forall fun i=>((mh i).snd.eq (md.comp (mh i).fst)).not)

theorem hostSupportCode_standardBorel (md : Measurable d) (mLt : Measurable fun p : Z×Z=>p.1<p.2) :
    StandardBorelSpace {p : HostSupportCode Z X // HostSupportValid d p} := by
  let _ : StandardBorelSpace (HostSupportCode Z X) := standardBorel_countable_sigma
  have h : Measurable (HostSupportValid d : HostSupportCode Z X→Prop) :=
    (measurable_countable_sigma_iff _).2 fun n=>hostSupportCode_valid_measurable md mLt
      (measurable_id : Measurable (id : (Fin n→Z×X)→(Fin n→Z×X)))
  exact h.setOf.standardBorel

theorem hostSupportNormalize_measurable {Y J : Type*} [MeasurableSpace Y] [Fintype J]
    (md : Measurable d) (mLt : Measurable fun p : Z×Z=>p.1<p.2)
    (g : Y→J→Z×X) (mg : ∀ i,Measurable fun y=>g y i)
    (hf : ∀ y i j,(g y i).1=(g y j).1→(g y i).2=(g y j).2) :
    Measurable fun y=>hostSupportNormalize d (g y) (hf y) := by
  apply measurable_of_selected_record _ (fun p : HostSupportChoice J=>fun y=>hostSupportCandidate p (g y))
  · intro p
    have m : Measurable (fun y i=>g y (p.2 i)) := measurable_pi_iff.2 fun i=>mg (p.2 i)
    have f : Measurable (@Sigma.mk ℕ (fun n=>Fin n→Z×X) p.1) := by
      intro U hU
      exact MeasurableSpace.measurableSet_iInf.1 hU p.1
    exact f.comp m
  · intro p
    have h₁ := hostSupportCode_valid_measurable md mLt
      (measurable_pi_iff.2 fun i=>mg (p.2 i))
    have h₂ : Measurable fun y=>∀ i,(g y i).2≠d (g y i).1→∃ j,g y (p.2 j)=g y i :=
      Measurable.forall fun i=>((mg i).snd.eq (md.comp (mg i).fst)).not.imp
        (Measurable.exists fun j=>(mg (p.2 j)).eq (mg i))
    have eq : {y | hostSupportNormalize d (g y) (hf y)=hostSupportCandidate p (g y)} =
        {y | HostSupportValid d (hostSupportCandidate p (g y)) ∧
          ∀ i,(g y i).2≠d (g y i).1→∃ j,g y (p.2 j)=g y i} :=
      Set.ext fun y=>hostSupportNormalize_candidate d (g y) (hf y) p
    rw [eq]
    exact (h₁.and h₂).setOf
  · intro y
    exact hostSupportNormalize_someCandidate d (g y) (hf y)

end Borel

#print axioms hostSupport_normal_exists
#print axioms hostSupportCode_standardBorel
#print axioms hostSupportNormalize_measurable

end
end InvariantsUniversality.MarkedTable
