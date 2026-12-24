import IUTSIClosedTestTransferStock
import Mathlib.Topology.Separation.GDelta

namespace InvariantsUniversality.NonarchimedeanTSI
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section
universe u v
variable {X : Type u} [TopologicalSpace X] {I : Type v}

theorem ClosedUnion.of_closed {C : Set X} (hC : IsClosed C) : ClosedUnion C :=
  ⟨fun _=>C,fun _=>hC,by ext x; exact ⟨fun h=>mem_iUnion.mpr ⟨0,h⟩,
    fun h=>by obtain ⟨_,hx⟩ := mem_iUnion.mp h; exact hx⟩⟩

theorem ClosedUnion.of_open [PerfectlyNormalSpace X] {C : Set X} (hC : IsOpen C) :
    ClosedUnion C := by
  obtain ⟨O,hO,he⟩ := hC.isClosed_compl.isGδ.eq_iInter_nat
  refine ⟨fun n=>(O n)ᶜ,fun n=>(hO n).isClosed_compl,?_⟩
  rw [←compl_iInter,←he,compl_compl]

theorem ClosedUnion.iUnion {J : Type*} [Countable J] {S : J→Set X}
    (hS : ∀ j,ClosedUnion (S j)) : ClosedUnion (⋃ j,S j) := by
  by_cases h : Nonempty J
  · let := h
    obtain ⟨v,hv⟩ := exists_surjective_nat (J×ℕ)
    choose F hF hEq using hS
    refine ⟨fun n=>F (v n).1 (v n).2,fun n=>hF _ _,?_⟩
    ext x
    constructor
    · intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      obtain ⟨m,hm⟩ := mem_iUnion.mp (hEq j ▸ hj)
      obtain ⟨n,hn⟩ := hv (j,m)
      exact mem_iUnion.mpr ⟨n,by simpa only [hn] using hm⟩
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨(v n).1,(hEq _).symm ▸ mem_iUnion.mpr ⟨(v n).2,hn⟩⟩
  · let : IsEmpty J := not_nonempty_iff.mp h
    simpa using (ClosedUnion.of_closed (X:=X) isClosed_empty)

theorem ClosedUnion.inter {A B : Set X} (ha : ClosedUnion A) (hb : ClosedUnion B) :
    ClosedUnion (A∩B) := by
  obtain ⟨A,hA,rfl⟩ := ha
  obtain ⟨B,hB,rfl⟩ := hb
  rw [iUnion_inter]
  exact ClosedUnion.iUnion fun i=>by
    rw [inter_iUnion]
    exact ClosedUnion.iUnion fun j=>ClosedUnion.of_closed ((hA i).inter (hB j))

theorem ClosedUnion.finset_inter {F : I→Set X} (s : Finset I)
    (h : ∀ i∈s,ClosedUnion (F i)) : ClosedUnion (⋂ i∈s,F i) := by
  induction s using Finset.induction with
  | empty => simpa using ClosedUnion.of_closed (X:=X) isClosed_univ
  | insert i t hi ih =>
    rw [Finset.set_biInter_insert]
    exact (h i (Finset.mem_insert_self _ _)).inter (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))

def closedBitBook (D : I→Set X) (x : X) (i : I) : Bool :=
  if x∈D i then true else false

def bookGraph (D : I→Set X) : Set (X×(I→Bool)) :=
  {z | z.2=closedBitBook D z.1}

abbrev BookGraph (D : I→Set X) := {z // z∈bookGraph D}

def liftBook (D : I→Set X) (x : X) : BookGraph D := ⟨(x,closedBitBook D x),rfl⟩

omit [TopologicalSpace X] in
theorem liftBook_surjective (D : I→Set X) : Surjective (liftBook D) := by
  rintro ⟨⟨x,b⟩,h⟩
  exact ⟨x,Subtype.ext (Prod.ext rfl h.symm)⟩

theorem isGδ_bookGraph [PerfectlyNormalSpace (X×(I→Bool))] [Countable I]
    (D : I→Set X) (hD : ∀ i,IsClosed (D i)) :
    IsGδ (bookGraph D) := by
  have he : bookGraph D = ⋂ i,((D i)×ˢ{b | b i=true}) ∪ ((D i)ᶜ ×ˢ {b | b i=false}) := by
    ext x
    change x.2=closedBitBook D x.1 ↔ _
    rw [funext_iff]
    simp only [mem_iInter,mem_union,mem_prod,mem_ofPred_eq]
    apply forall_congr'
    intro i
    by_cases h : x.1∈D i <;> simp [closedBitBook,h]
  rw [he]
  apply IsGδ.iInter
  intro i
  have htrue : IsClosed {b : I→Bool | b i=true} :=
    isClosed_eq (continuous_apply i) continuous_const
  have hfalse : IsOpen {b : I→Bool | b i=false} := by
    change IsOpen ((fun b : I→Bool=>b i) ⁻¹' {false})
    exact (isOpen_discrete _).preimage (continuous_apply i)
  exact ((hD i).prod htrue).isGδ.union (((hD i).isOpen_compl.prod hfalse).isGδ)

theorem closedUnion_bit_condition [PerfectlyNormalSpace X]
    (D : I→Set X) (hD : ∀ i,IsClosed (D i)) (i : I) (P : Set Bool) :
    ClosedUnion {x : X | closedBitBook D x i∈P} := by
  have he : {x : X | closedBitBook D x i∈P} =
      ⋃ b : P,{x | closedBitBook D x i=b.val} := by ext x; simp
  rw [he]
  apply ClosedUnion.iUnion
  intro b
  cases h : b.val with
  | false =>
    simpa [h,closedBitBook,Set.compl_def] using ClosedUnion.of_open ((hD i).isOpen_compl)
  | true =>
    simpa [h,closedBitBook] using ClosedUnion.of_closed (hD i)

theorem open_liftBook_preimage [SecondCountableTopology X] [PerfectlyNormalSpace X] [Countable I]
    (D : I→Set X) (hD : ∀ i,IsClosed (D i)) {O : Set (BookGraph D)} (hO : IsOpen O) :
    ClosedUnion (liftBook D ⁻¹' O) := by
  obtain ⟨W,hW,rfl⟩ := isOpen_induced_iff.mp hO
  let encode (x : X) := (x,closedBitBook D x)
  change ClosedUnion (encode ⁻¹' W)
  have small (z : W) : ∃ V : Set (X×(I→Bool)),IsOpen V ∧ z.val∈V ∧
      V⊆W ∧ ClosedUnion (encode ⁻¹' V) := by
    obtain ⟨U,Q,hU,hQ,hx,hb,hsub⟩ := isOpen_prod_iff.mp hW z.val.1 z.val.2 z.property
    obtain ⟨J,R,hR,hRQ⟩ := isOpen_pi_iff.mp hQ z.val.2 hb
    refine ⟨U ×ˢ Set.pi (J : Set I) R,
      hU.prod (isOpen_set_pi J.finite_toSet fun i hi=>(hR i hi).1),
      ⟨hx,fun i hi=>(hR i hi).2⟩,((Set.prod_mono subset_rfl hRQ).trans hsub),?_⟩
    have he : encode ⁻¹' (U×ˢSet.pi (J : Set I) R) =
      U ∩ ⋂ i∈J,{x | closedBitBook D x i∈R i} := by ext x; simp [encode,Set.mem_pi]
    rw [he]
    exact (ClosedUnion.of_open hU).inter
      (ClosedUnion.finset_inter J fun i _=>closedUnion_bit_condition D hD i (R i))
  choose V hV hVmem hVsub hF using small
  have hCov : W⊆⋃ z,V z := fun _ hz=>mem_iUnion.mpr ⟨⟨_,hz⟩,hVmem _⟩
  obtain ⟨J,cJ,hJ⟩ := (HereditarilyLindelofSpace.isLindelof W).elim_countable_subcover V hV hCov
  have he : W=⋃ z : J,V z.val := by
    refine le_antisymm ?_ (iUnion_subset fun z=>hVsub z.val)
    intro z hz
    obtain ⟨w,hw⟩ := mem_iUnion.mp (hJ hz)
    obtain ⟨hwJ,hwV⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨⟨w,hwJ⟩,hwV⟩
  let : Countable J := cJ.to_subtype
  rw [he,preimage_iUnion]
  exact ClosedUnion.iUnion fun z=>hF z.val

end
end InvariantsUniversality.NonarchimedeanTSI

#print axioms InvariantsUniversality.NonarchimedeanTSI.isGδ_bookGraph
#print axioms InvariantsUniversality.NonarchimedeanTSI.open_liftBook_preimage
