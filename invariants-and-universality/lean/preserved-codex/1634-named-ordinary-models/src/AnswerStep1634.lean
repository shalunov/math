import ExactSigns1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i x y z w q d e r p f g u J F X A O H : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

def InStep (M T A p q : ZFSet.{u}) :=
  ∀ x ∈ A, ∀ y ∈ M, GHas M .signs p y → ∀ k ∈ M, ∀ z ∈ M,
    (z = pair x y ∨ z = pair y x) → RequestKey M z k → pair k q ∈ T

def StepCode (C : Comparison P O H) (J X A : ZFSet.{u}) :=
  relation (prod omega C.graph.carrier) C.graph.carrier
    (fun z q => ∃ p ∈ M, Part M false z p ∧ InStep M (Answers C J X) A p q)

set_option maxHeartbeats 4200000 in
include B v s in
theorem step_code_in (am : A ∈ M) : StepCode C J X A ∈ M := by
  have u := B.space
  have L := C.graph.carrier_mem
  have a := (two am (answers_in B v C s.book.mem s.raw)).cons (B.transitive B.nat omega_zero)
  have w := (a.cons L).cons (u.prod B.nat L)
  apply relation_mem u (u.prod B.nat L) L a
  simp only [Part,InStep,GHas,PartsG,FieldG.read,RequestKey,Img]
  space_def u w

include B v s in
theorem step_allowed (m : Support M c b a A) (h : GView C q d e r) (n : ReadyList C J A q)
    {j} (l : j ∈ omega) : ∃ t : C.graph.Conditions, pair t.val (GData q d e r) ∈ C.graph.orderCode ∧
      pair (pair j (GData q d e r)) t.val ∈ StepCode C J X A := by
  obtain ⟨t,k,a,u⟩ := decide_crossings B v s h m n
  have i := C.graph.down C.graph.carrier_mem h.valid
  refine ⟨t,k,rel_mem.mpr ⟨pair_mem_prod.mpr ⟨l,h.valid⟩,t.property,_,i,
    ⟨_,B.transitive B.nat l,rfl⟩,?_⟩⟩
  intro x xm y _ ym z _ p _ o f
  have y' := (h.field B .signs).mp ym
  rcases o with rfl|rfl
  · obtain ⟨_,_,_,_,_,rfl,rfl,j,rfl⟩ := request_key f
    obtain ⟨ic,xb,_⟩ := Paint.typed m xm
    obtain ⟨_,yb,wb⟩ := Paint.typed h.entries y'
    exact (answer_iff B v s.raw t ic xb yb wb).mpr (a _ _ _ _ _ xm y' j)
  obtain ⟨_,_,_,_,_,rfl,rfl,j,rfl⟩ := request_key f
  obtain ⟨ic,xb,_⟩ := Paint.typed h.entries y'
  obtain ⟨_,yb,wb⟩ := Paint.typed m xm
  exact (answer_iff B v s.raw t ic xb yb wb).mpr (u _ _ _ _ _ y' xm j)

end IU1634.Internal
