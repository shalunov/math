module
public import IUPrintedBrunnianSupportExactStock
public import Mathlib.Algebra.DirectSum.Module
public import UniformArrayBitsExact
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import IUPrintedBorelTensorGroupLowerStock
public import JointGroupsEmbedSmallDivisibleExact
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Tactic.Group
public import IUPrintedBorelTensorGroupUpperStock
public import KunenBorelShiftExact
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section
namespace InvariantsUniversality.Deletion
open scoped commutatorElement
universe u v
noncomputable section

variable {I : Type u} {G : Type v} [Group G] [DecidableEq I]

def kernelCommutator (K : Subgroup G) : Subgroup G := ⁅(⊤ : Subgroup G),K⁆

instance kernelCommutator_normal (K : Subgroup G) [K.Normal] : (kernelCommutator K).Normal := by
  unfold kernelCommutator
  infer_instance

abbrev KernelAmbient (K : Subgroup G) [K.Normal] := G⧸kernelCommutator K

def kernelAmbientMap (K : Subgroup G) [K.Normal] : G→*KernelAmbient K := QuotientGroup.mk' _

def kernelCentral (K : Subgroup G) [K.Normal] : Subgroup (KernelAmbient K) :=
  K.map (kernelAmbientMap K)

theorem kernelCentral_le_center (K : Subgroup G) [K.Normal] : kernelCentral K ≤ Subgroup.center (KernelAmbient K) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [Subgroup.mem_center_iff]
  intro y
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (kernelCommutator K) y
  apply commutatorElement_eq_one_iff_mul_comm.mp
  change ⁅kernelAmbientMap K g,kernelAmbientMap K x⁆=1
  rw [←map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hx)

instance kernelCentral_commGroup (K : Subgroup G) [K.Normal] : CommGroup ↥(kernelCentral K) :=
  { (kernelCentral K).toGroup with
    mul_comm := fun x y=>Subtype.ext ((Subgroup.mem_center_iff.mp (kernelCentral_le_center K y.property)) x.val) }

def kernelElem (K : Subgroup G) [K.Normal] (x : G) (hx : x∈K) : kernelCentral K :=
  ⟨kernelAmbientMap K x,⟨x,hx,rfl⟩⟩

def kernelProjection (K : Subgroup G) [K.Normal] : K→*kernelCentral K :=
  ((kernelAmbientMap K).comp K.subtype).codRestrict (kernelCentral K) fun x=>⟨x.val,x.property,rfl⟩

theorem kernelProjection_surj (K : Subgroup G) [K.Normal] : Function.Surjective (kernelProjection K) := by
  rintro ⟨_,⟨x,hx,rfl⟩⟩
  exact ⟨⟨x,hx⟩,rfl⟩

theorem kernelComm_preserved {K : Subgroup G} (f : G→*G) (hf : K.map f≤K) :
    (kernelCommutator K).map f≤kernelCommutator K := by
  unfold kernelCommutator
  rw [Subgroup.map_commutator]
  exact Subgroup.commutator_mono le_top hf

def kernelAmbientEndo (K : Subgroup G) [K.Normal] (f : G→*G) (hf : K.map f≤K) :
    KernelAmbient K→*KernelAmbient K :=
  QuotientGroup.map (kernelCommutator K) (kernelCommutator K) f (Subgroup.map_le_iff_le_comap.mp (kernelComm_preserved f hf))

def kernelEndo (K : Subgroup G) [K.Normal] (f : G→*G) (hf : K.map f≤K) :
    kernelCentral K→*kernelCentral K :=
  ((kernelAmbientEndo K f hf).comp (kernelCentral K).subtype).codRestrict (kernelCentral K) (by
    rintro ⟨_,⟨x,hx,rfl⟩⟩
    exact ⟨f x,hf ⟨x,hx,rfl⟩,rfl⟩)

theorem kernelEndo_elem (K : Subgroup G) [K.Normal] (f : G→*G) (hf : K.map f≤K)
    (x : G) (hx : x∈K) :
    kernelEndo K f hf (kernelElem K x hx)=kernelElem K (f x) (hf ⟨x,hx,rfl⟩) := rfl

namespace DeletableGenerators

variable (D : DeletableGenerators I G) {K : Subgroup G} [K.Normal]
variable (hK : D.finiteCuts.Invariant K)

def kernelCut (S : Finset I) : kernelCentral K→*kernelCentral K :=
  kernelEndo K (D.restrict S) (by rintro _ ⟨x,hx,rfl⟩; exact hK _ _ hx)

theorem kernelCut_comm (S T : Finset I) (x : kernelCentral K) :
    D.kernelCut hK S (D.kernelCut hK T x)=D.kernelCut hK T (D.kernelCut hK S x) := by
  obtain ⟨_,⟨x,hx,rfl⟩⟩ := x
  apply Subtype.ext
  change kernelAmbientMap K (D.restrict S (D.restrict T x))=kernelAmbientMap K (D.restrict T (D.restrict S x))
  rw [show D.restrict S (D.restrict T x)=D.restrict T (D.restrict S x) from D.finiteCuts.cut_comm S T x]

theorem brunnian_restrict (S T : Finset I) (x : G) (hx : x∈D.finiteCuts.brunnian T) :
    D.restrict S x=(if T⊆S then x else 1) := by
  obtain ⟨hFixed,hKill⟩ := (D.finiteCuts.brunnian_read T x).mp hx
  change D.restrict T x=x at hFixed
  by_cases ht : T⊆S
  · rw [ite_eq_left ht]
    calc
      _ = D.restrict S (D.restrict T x) := by rw [hFixed]
      _ = D.restrict T x := D.finiteCuts.cut_of_subset ht x
      _ = x := hFixed
  · rw [ite_eq_right ht]
    obtain ⟨i,hi,hS⟩ := Finset.not_subset.mp ht
    have hsub : S∩T⊆T.erase i := by
      intro j hj
      obtain ⟨hjS,hjT⟩ := Finset.mem_inter.mp hj
      exact Finset.mem_erase.mpr ⟨fun h=>hS (h ▸ hjS),hjT⟩
    have e := congrArg (fun f : G→*G=>f x) (D.restrict_inter_hom S T)
    change D.restrict S (D.restrict T x)=D.restrict (S∩T) x at e
    rw [hFixed] at e
    have e' := congrArg (fun f : G→*G=>f x) (D.restrict_inter_hom (S∩T) (T.erase i))
    change D.restrict (S∩T) (D.restrict (T.erase i) x)=D.restrict ((S∩T)∩T.erase i) x at e'
    rw [Finset.inter_eq_left.mpr hsub,show D.restrict (T.erase i) x=1 from hKill i hi,map_one] at e'
    exact e.trans e'.symm

def kernelSelector (S : Finset I) : kernelCentral K→*kernelCentral K :=
  (CommutativeDescent.foldDifference (fun i=>D.kernelCut hK (S.erase i)) S.toList).comp (D.kernelCut hK S)

theorem kernel_cut_on_brunnian (S T : Finset I) (x : G) (hx : x∈K) (hbr : x∈D.finiteCuts.brunnian T) :
    D.kernelCut hK S (kernelElem K x hx)=(if T⊆S then kernelElem K x hx else 1) := by
  by_cases h : T⊆S
  · rw [ite_eq_left h]
    apply Subtype.ext
    change kernelAmbientMap K (D.restrict S x)=kernelAmbientMap K x
    rw [D.brunnian_restrict S T x hbr,ite_eq_left h]
  · rw [ite_eq_right h]
    apply Subtype.ext
    change kernelAmbientMap K (D.restrict S x)=1
    rw [D.brunnian_restrict S T x hbr,ite_eq_right h,map_one]

theorem kernel_selector_on_brunnian (S T : Finset I) (x : G) (hx : x∈K) (hbr : x∈D.finiteCuts.brunnian T) :
    D.kernelSelector hK S (kernelElem K x hx)=(if T=S then kernelElem K x hx else 1) := by
  change CommutativeDescent.foldDifference (fun i=>D.kernelCut hK (S.erase i)) S.toList
    (D.kernelCut hK S (kernelElem K x hx))=_
  rw [D.kernel_cut_on_brunnian hK S T x hx hbr]
  by_cases h : T=S
  · subst T
    rw [ite_eq_left (show S⊆S from fun _ hi=>hi),ite_eq_left rfl]
    apply CommutativeDescent.foldDifference_eq_self
    intro i hi
    have hnot : ¬ S⊆S.erase i := fun e=>Finset.notMem_erase i S (e (Finset.mem_toList.mp hi))
    rw [D.kernel_cut_on_brunnian hK (S.erase i) S x hx hbr,ite_eq_right hnot]
  · rw [ite_eq_right h]
    by_cases hTS : T⊆S
    · rw [ite_eq_left hTS]
      have hn : ¬ S⊆T := fun hn=>h (Finset.Subset.antisymm hTS hn)
      obtain ⟨i,hi,hit⟩ := Finset.not_subset.mp hn
      have hsmall : T⊆S.erase i := fun j hj=>Finset.mem_erase.mpr ⟨fun e=>hit (e ▸ hj),hTS hj⟩
      apply CommutativeDescent.foldDifference_eq_one_of_fixed _ i
        (fun j y=>D.kernelCut_comm hK (S.erase i) (S.erase j) y) S.toList (Finset.mem_toList.mpr hi)
      rw [D.kernel_cut_on_brunnian hK (S.erase i) T x hx hbr,ite_eq_left hsmall]
    · rw [ite_eq_right hTS,map_one]

def localCentral (S : Finset I) : Subgroup (kernelCentral K) :=
  ((D.finiteCuts.brunnian S).subgroupOf K).map (kernelProjection K)

theorem selector_on_localCentral (S T : Finset I) (a : kernelCentral K) (ha : a∈D.localCentral (K:=K) T) :
    D.kernelSelector hK S a=(if T=S then a else 1) := by
  obtain ⟨x,hx,rfl⟩ := ha
  exact D.kernel_selector_on_brunnian hK S T x.val x.property hx

end DeletableGenerators
end
end InvariantsUniversality.Deletion

#print axioms InvariantsUniversality.Deletion.DeletableGenerators.selector_on_localCentral

@[expose] public section
namespace InvariantsUniversality.Deletion
universe u v
noncomputable section

variable {I : Type u} {G : Type v} [Group G] [DecidableEq I]

abbrev AdmittedSupport (I : Type u) (c : ℕ) := {S : Finset I // 0<S.card ∧ S.card≤c}

namespace DeletableGenerators

variable (D : DeletableGenerators I G) {K : Subgroup G} [K.Normal]
variable (hK : D.finiteCuts.Invariant K)

include hK in
theorem kernelLocal_iSup_eq_top (c : ℕ) (hc : centralLayer G c=⊥) :
    (⨆ S : AdmittedSupport I c,D.localCentral (K:=K) S.val)=⊤ := by
  let A := ⨆ S : AdmittedSupport I c,D.localCentral (K:=K) S.val
  have hclosure : Subgroup.closure (D.finiteCuts.localGenerators K c) ≤
      (A.map (kernelCentral K).subtype).comap (kernelAmbientMap K) := by
    rw [Subgroup.closure_le]
    rintro x ⟨S,hNZ,hSmall,hx,hbr⟩
    let j : AdmittedSupport I c := ⟨S,hNZ,hSmall⟩
    have hj : kernelElem K x hx∈D.localCentral (K:=K) j.val := ⟨⟨x,hx⟩,hbr,rfl⟩
    have hA : kernelElem K x hx∈A := (le_iSup (fun j : AdmittedSupport I c=>D.localCentral (K:=K) j.val) j) hj
    exact ⟨kernelElem K x hx,hA,rfl⟩
  have h : K ≤ (A.map (kernelCentral K).subtype).comap (kernelAmbientMap K) :=
    (D.finiteCuts.kernel_le_closure_local K c hK (D.brunnian_above_nilpotencyClass c hc)).trans hclosure
  apply le_antisymm le_top
  rintro ⟨_,⟨x,hx,rfl⟩⟩ _
  obtain ⟨a,ha,he⟩ := h hx
  change kernelElem K x hx∈A
  rw [← (Subtype.ext he : a=kernelElem K x hx)]
  exact ha

def kernelLocalModule (S : Finset I) : Submodule ℤ (Additive ↥(kernelCentral K)) :=
  (D.localCentral (K:=K) S).toAddSubgroup.toIntSubmodule

def kernelSelectorLinear (S : Finset I) : Additive ↥(kernelCentral K) →ₗ[ℤ] Additive ↥(kernelCentral K) :=
  (D.kernelSelector hK S).toAdditive.toIntLinearMap

theorem selectorLinear_on_kernelLocalModule (S T : Finset I)
    (x : Additive ↥(kernelCentral K)) (hx : x∈D.kernelLocalModule (K:=K) T) :
    D.kernelSelectorLinear hK S x=(if T=S then x else 0) := by
  exact D.selector_on_localCentral hK S T x hx

include hK in
theorem kernelLocals_iSupIndep (c : ℕ) :
    iSupIndep (fun S : AdmittedSupport I c=>D.kernelLocalModule (K:=K) S.val) := by
  rw [iSupIndep_def]
  intro S
  let f := D.kernelSelectorLinear hK S.val
  have hOthers : (⨆ T : AdmittedSupport I c, ⨆ _ : T≠S,D.kernelLocalModule (K:=K) T.val) ≤ LinearMap.ker f := by
    apply iSup_le
    intro T
    apply iSup_le
    intro hTS x hx
    have hn : T.val≠S.val := fun h=>hTS (Subtype.ext h)
    change f x=0
    rw [show f x=D.kernelSelectorLinear hK S.val x from rfl,D.selectorLinear_on_kernelLocalModule hK S.val T.val x hx,ite_eq_right hn]
  apply (Submodule.disjoint_def).mpr
  intro x hx hxo
  have h₁ : f x=x := by
    change D.kernelSelectorLinear hK S.val x=x
    rw [D.selectorLinear_on_kernelLocalModule hK S.val S.val x hx,ite_eq_left rfl]
  have h₂ : f x=0 := hOthers hxo
  exact h₁.symm.trans h₂

include hK in
theorem kernelLocalModule_iSup_eq_top (c : ℕ) (hc : centralLayer G c=⊥) :
    (⨆ S : AdmittedSupport I c,D.kernelLocalModule (K:=K) S.val)=⊤ := by
  let E : Subgroup ↥(kernelCentral K) ≃o Submodule ℤ (Additive ↥(kernelCentral K)) :=
    Subgroup.toAddSubgroup.trans AddSubgroup.toIntSubmodule
  change (⨆ S : AdmittedSupport I c,E (D.localCentral (K:=K) S.val))=⊤
  rw [←E.map_iSup,D.kernelLocal_iSup_eq_top hK c hc,E.map_top]

include hK in
theorem centralKernel_isInternal_localSupports (c : ℕ) (hc : centralLayer G c=⊥) :
    DirectSum.IsInternal (fun S : AdmittedSupport I c=>D.kernelLocalModule (K:=K) S.val) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (D.kernelLocals_iSupIndep hK c) (D.kernelLocalModule_iSup_eq_top hK c hc)

end DeletableGenerators
end
end InvariantsUniversality.Deletion

#print axioms InvariantsUniversality.Deletion.DeletableGenerators.centralKernel_isInternal_localSupports

@[expose] public section
namespace InvariantsUniversality.Deletion
open scoped commutatorElement
universe u v w
noncomputable section

variable {I : Type u} {G : Type v} {H : Type w} [Group G] [Group H] [DecidableEq I]

theorem kernelCommutator_map_le_of_map_le (f : G→*H) (K : Subgroup G) (L : Subgroup H)
    (h : K.map f≤L) : (kernelCommutator K).map f≤kernelCommutator L := by
  unfold kernelCommutator
  rw [Subgroup.map_commutator]
  exact Subgroup.commutator_mono le_top h

def kernelAmbientMapOf (f : G→*H) (K : Subgroup G) (L : Subgroup H) [K.Normal] [L.Normal]
    (h : K.map f≤L) : KernelAmbient K→*KernelAmbient L :=
  QuotientGroup.map _ _ f (Subgroup.map_le_iff_le_comap.mp (kernelCommutator_map_le_of_map_le f K L h))

theorem kernelAmbientMapOf_mk (f : G→*H) (K : Subgroup G) (L : Subgroup H) [K.Normal] [L.Normal]
    (h : K.map f≤L) (x : G) :
    kernelAmbientMapOf f K L h (kernelAmbientMap K x) = kernelAmbientMap L (f x) := rfl

theorem kernelAmbientMapOf_leftInverse (f : G→*H) (g : H→*G) (hf : Function.LeftInverse g f)
    (K : Subgroup G) (L : Subgroup H) [K.Normal] [L.Normal]
    (h₁ : K.map f≤L) (h₂ : L.map g≤K) :
    Function.LeftInverse (kernelAmbientMapOf g L K h₂) (kernelAmbientMapOf f K L h₁) := by
  intro x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (kernelCommutator K) x
  change kernelAmbientMapOf g L K h₂ (kernelAmbientMapOf f K L h₁ (kernelAmbientMap K y)) = _
  rw [kernelAmbientMapOf_mk,kernelAmbientMapOf_mk,hf]
  rfl

namespace DeletableGenerators

variable (D : DeletableGenerators I G) {K : Subgroup G} [K.Normal]
variable (hK : D.finiteCuts.Invariant K)

def supportSubgroup (S : Finset I) : Subgroup G := (D.restrict S).range

def localKernel (S : Finset I) : Subgroup (D.supportSubgroup S) := K.comap (D.supportSubgroup S).subtype

instance localKernel_normal (S : Finset I) : (D.localKernel (K:=K) S).Normal := by
  unfold localKernel
  infer_instance

def supportRetraction (S : Finset I) : G→*D.supportSubgroup S := (D.restrict S).rangeRestrict

theorem supportRetraction_leftInverse (S : Finset I) :
    Function.LeftInverse (D.supportRetraction S) (D.supportSubgroup S).subtype := by
  rintro ⟨_,⟨x,rfl⟩⟩
  exact Subtype.ext (D.finiteCuts.cut_of_subset (fun _ hx=>hx) x)

omit [K.Normal] in
theorem localKernel_map_le (S : Finset I) :
    (D.localKernel (K:=K) S).map (D.supportSubgroup S).subtype≤K := by
  rintro _ ⟨x,hx,rfl⟩
  exact hx

omit [K.Normal] in
include hK in
theorem kernel_retract_le (S : Finset I) :
    K.map (D.supportRetraction S) ≤ D.localKernel (K:=K) S := by
  rintro _ ⟨x,hx,rfl⟩
  exact hK S x hx

def localAmbientInclusion (S : Finset I) : KernelAmbient (D.localKernel (K:=K) S)→*KernelAmbient K :=
  kernelAmbientMapOf (D.supportSubgroup S).subtype _ _ (D.localKernel_map_le S)

def localAmbientRetraction (S : Finset I) : KernelAmbient K→*KernelAmbient (D.localKernel (K:=K) S) :=
  kernelAmbientMapOf (D.supportRetraction S) _ _ (D.kernel_retract_le hK S)

theorem localAmbient_split (S : Finset I) :
    Function.LeftInverse (D.localAmbientRetraction hK S) (D.localAmbientInclusion (K:=K) S) :=
  kernelAmbientMapOf_leftInverse _ _ (D.supportRetraction_leftInverse S) _ _ _ _

include hK in
theorem localRelations_literal_iff (S : Finset I) (x y : D.supportSubgroup S) :
    kernelAmbientMap K x.val=kernelAmbientMap K y.val ↔
      kernelAmbientMap (D.localKernel (K:=K) S) x=kernelAmbientMap (D.localKernel (K:=K) S) y := by
  change D.localAmbientInclusion S (kernelAmbientMap (D.localKernel (K:=K) S) x) =
      D.localAmbientInclusion S (kernelAmbientMap (D.localKernel (K:=K) S) y) ↔ _
  exact (D.localAmbient_split hK S).injective.eq_iff

end DeletableGenerators
end
end InvariantsUniversality.Deletion

#print axioms InvariantsUniversality.Deletion.DeletableGenerators.localRelations_literal_iff

@[expose] public section
namespace InvariantsUniversality.Deletion.CentralPushout
universe u v
noncomputable section

variable {B : Type u} {D : Type v} [Group B] [CommGroup D]
variable (A : Subgroup B) [Fact (A≤Subgroup.center B)] (η : A→*D)

def graphMap : A→*(B×D) where
  toFun a := (a.val,(η a)⁻¹)
  map_one' := by simp
  map_mul' x y := by
    ext
    · rfl
    · change (η (x*y))⁻¹=(η x)⁻¹*(η y)⁻¹
      rw [map_mul,mul_inv_rev,mul_comm]

def centralGraph : Subgroup (B×D) := (graphMap A η).range

theorem graph_le_center : centralGraph A η≤Subgroup.center (B×D) := by
  rintro _ ⟨a,rfl⟩
  rw [Subgroup.mem_center_iff]
  intro x
  apply Prod.ext
  · exact Subgroup.mem_center_iff.mp ((Fact.out : A≤Subgroup.center B) a.property) x.1
  · exact mul_comm _ _

scoped instance centralGraph_normal : (centralGraph A η).Normal :=
  Subgroup.normal_of_le_center (graph_le_center A η)

abbrev Pushout := (B×D)⧸centralGraph A η

def mk : B×D→*Pushout A η := QuotientGroup.mk' _

def insertBase : B→*Pushout A η where
  toFun x := mk A η (x,1)
  map_one' := map_one _
  map_mul' x y := by
    rw [←map_mul]
    change mk A η (x*y,1)=mk A η (x*y,1*1)
    rw [mul_one]

def insertCentral : D→*Pushout A η where
  toFun x := mk A η (1,x)
  map_one' := map_one _
  map_mul' x y := by
    rw [←map_mul]
    change mk A η (1,x*y)=mk A η (1*1,x*y)
    rw [mul_one]

theorem mk_pair_eq_one (x : B) (d : D) :
    mk A η (x,d)=1 ↔ ∃ a : A,a.val=x ∧ (η a)⁻¹=d := by
  rw [show mk A η (x,d)=1 ↔ (x,d)∈centralGraph A η from QuotientGroup.eq_one_iff _]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,congrArg Prod.fst ha,congrArg Prod.snd ha⟩
  · rintro ⟨a,hx,hd⟩
    exact ⟨a,Prod.ext hx hd⟩

theorem insertBase_exact_kernel (x : B) :
    insertBase A η x=1 ↔ ∃ a : A,a.val=x ∧ η a=1 := by
  change mk A η (x,1)=1 ↔ _
  rw [mk_pair_eq_one]
  simp only [inv_eq_one]

theorem insertCentral_injective : Function.Injective (insertCentral A η) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro x hx
  change mk A η (1,x)=1 at hx
  obtain ⟨a,ha,he⟩ := (mk_pair_eq_one A η 1 x).mp hx
  have ha1 : a=1 := Subtype.ext ha
  rw [ha1,map_one,inv_one] at he
  exact he.symm

theorem insertBase_agrees_on_A (a : A) :
    insertBase A η a.val=insertCentral A η (η a) := by
  apply mul_inv_eq_one.mp
  change mk A η (a.val,1)*(mk A η (1,η a))⁻¹=1
  rw [←map_inv,←map_mul]
  change mk A η (a.val*1⁻¹,1*(η a)⁻¹)=1
  rw [inv_one,mul_one,one_mul]
  exact (mk_pair_eq_one A η _ _).2 ⟨a,rfl,rfl⟩

scoped instance centralSubgroup_normal : A.Normal := Subgroup.normal_of_le_center (Fact.out : A≤Subgroup.center B)

def lowerRead : Pushout A η→*(B⧸A) :=
  QuotientGroup.lift (centralGraph A η)
    ((QuotientGroup.mk' A).comp (MonoidHom.fst B D))
    (by
      rintro _ ⟨a,rfl⟩
      exact (QuotientGroup.eq_one_iff _).2 a.property)

theorem lowerRead_mk (x : B×D) :
    lowerRead A η (mk A η x)=QuotientGroup.mk' A x.1 := rfl

theorem lowerRead_surj : Function.Surjective (lowerRead A η) := by
  intro y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective A y
  exact ⟨mk A η (x,1),rfl⟩

theorem lowerRead_kernel_eq_centralRange :
    (lowerRead A η).ker=(insertCentral A η).range := by
  ext x
  constructor
  · intro h
    obtain ⟨⟨b,d⟩,rfl⟩ := QuotientGroup.mk'_surjective (centralGraph A η) x
    have hb : b∈A := (QuotientGroup.eq_one_iff _).1 h
    let a : A := ⟨b,hb⟩
    refine ⟨η a*d,?_⟩
    have e : mk A η (b,d)=insertBase A η b*insertCentral A η d := by
      change _=mk A η (b,1)*mk A η (1,d)
      rw [←map_mul]
      change mk A η (b,d)=mk A η (b*1,1*d)
      rw [mul_one,one_mul]
    change insertCentral A η (η a*d)=mk A η (b,d)
    rw [e,show insertBase A η b=insertCentral A η (η a) from insertBase_agrees_on_A A η a,map_mul]
  · rintro ⟨d,rfl⟩
    change QuotientGroup.mk' A 1=1
    exact map_one _

end
end InvariantsUniversality.Deletion.CentralPushout

#print axioms InvariantsUniversality.Deletion.CentralPushout.insertBase_exact_kernel
#print axioms InvariantsUniversality.Deletion.CentralPushout.lowerRead_kernel_eq_centralRange

@[expose] public section
namespace InvariantsUniversality.Deletion
open scoped commutatorElement CentralPushout
universe u v w
noncomputable section

variable {F : Type u} {P : Type v} {V : Type w} [Group F] [Group P] [CommGroup V]

theorem kernelCommutator_le (K : Subgroup F) [K.Normal] : kernelCommutator K≤K :=
  Subgroup.commutator_le_right (⊤ : Subgroup F) K

def canonicalLowerMap (K : Subgroup F) [K.Normal] : KernelAmbient K →* (F⧸K) :=
  QuotientGroup.map _ _ (MonoidHom.id F) (kernelCommutator_le K)

theorem canonicalLower_mk (K : Subgroup F) [K.Normal] (x : F) :
    canonicalLowerMap K (kernelAmbientMap K x)=QuotientGroup.mk' K x := rfl

theorem canonicalLower_surj (K : Subgroup F) [K.Normal] : Function.Surjective (canonicalLowerMap K) := by
  intro y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective K y
  exact ⟨kernelAmbientMap K x,rfl⟩

theorem canonicalLower_kernel (K : Subgroup F) [K.Normal] :
    (canonicalLowerMap K).ker=kernelCentral K := by
  ext x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (kernelCommutator K) x
  change QuotientGroup.mk' K y=1 ↔ kernelAmbientMap K y∈kernelCentral K
  constructor
  · intro h
    exact ⟨y,(QuotientGroup.eq_one_iff y).mp h,rfl⟩
  · rintro ⟨z,hz,he⟩
    have e := congrArg (canonicalLowerMap K) he
    change QuotientGroup.mk' K z=QuotientGroup.mk' K y at e
    rw [←e]
    exact (QuotientGroup.eq_one_iff z).mpr hz

theorem kernelAmbient_mem_center_image_iff (K : Subgroup F) [K.Normal] (x : F) :
    kernelAmbientMap K x∈kernelCentral K ↔ x∈K := by
  rw [←canonicalLower_kernel K]
  exact QuotientGroup.eq_one_iff x

instance kernelCentral_normal (K : Subgroup F) [K.Normal] : (kernelCentral K).Normal :=
  Subgroup.normal_of_le_center (kernelCentral_le_center K)

def canonicalLowerEquiv (K : Subgroup F) [K.Normal] :
    (KernelAmbient K ⧸ kernelCentral K) ≃* (F⧸K) :=
  QuotientGroup.liftEquiv _ (canonicalLower_surj K) (canonicalLower_kernel K).symm

namespace CentralPushout

variable (L : Subgroup P) [L.Normal]
variable (η : kernelCentral L→*V)

scoped instance centerFact : Fact (kernelCentral L≤Subgroup.center (KernelAmbient L)) :=
  ⟨kernelCentral_le_center L⟩

def canonicalUnitMap : P→* Pushout (kernelCentral L) η :=
  (insertBase (kernelCentral L) η).comp (kernelAmbientMap L)

theorem canonicalUnitMap_eq_one (x : P) :
    canonicalUnitMap L η x=1 ↔ ∃ hx : x∈L,η (kernelElem L x hx)=1 := by
  change insertBase (kernelCentral L) η (kernelAmbientMap L x)=1 ↔ _
  rw [insertBase_exact_kernel]
  constructor
  · rintro ⟨a,he,ha⟩
    have hx : x∈L := (kernelAmbient_mem_center_image_iff L x).mp (he ▸ a.property)
    exact ⟨hx,(Subtype.ext he : a=kernelElem L x hx) ▸ ha⟩
  · rintro ⟨hx,hη⟩
    exact ⟨kernelElem L x hx,rfl,hη⟩

variable {K R : Subgroup F} [K.Normal] [R.Normal]
variable (f : F→*P) (g : P→*F) (hgf : Function.LeftInverse g f)
variable (hf : K.map f≤L) (hg : L.map g≤K)
variable (hValue : ∀ x (hx : x∈K),η (kernelElem L (f x) (hf ⟨x,hx,rfl⟩))=1 ↔ x∈R)
variable (hR : R≤K)

omit [K.Normal] [R.Normal] in
include hgf hg hValue hR in
theorem guest_ker_exact :
    ((canonicalUnitMap L η).comp f).ker=R := by
  ext x
  change canonicalUnitMap L η (f x)=1 ↔ x∈R
  rw [canonicalUnitMap_eq_one]
  constructor
  · rintro ⟨hx,hη⟩
    have hk : x∈K := hgf x ▸ hg (show g (f x)∈L.map g from ⟨f x,hx,rfl⟩)
    exact (hValue x hk).mp hη
  · intro hx
    exact ⟨hf ⟨x,hR hx,rfl⟩,(hValue x (hR hx)).mpr hx⟩

def guestEmbedding : (F⧸R) →* Pushout (kernelCentral L) η :=
  QuotientGroup.lift R ((canonicalUnitMap L η).comp f) (guest_ker_exact L η f g hgf hf hg hValue hR).ge

omit [K.Normal] in
theorem guestEmbedding_injective : Function.Injective (guestEmbedding L η f g hgf hf hg hValue hR) :=
  (QuotientGroup.injective_lift_iff _ _ _).mpr (guest_ker_exact L η f g hgf hf hg hValue hR).symm

end CentralPushout
end
end InvariantsUniversality.Deletion

#print axioms InvariantsUniversality.Deletion.canonicalLowerEquiv
#print axioms InvariantsUniversality.Deletion.CentralPushout.guestEmbedding_injective

@[expose] public section
namespace InvariantsUniversality.Deletion
open scoped DirectSum
universe u v w
noncomputable section
open Classical

variable {I : Type u} {G : Type v} {V : Type w} [Group G] [CommGroup V] [DecidableEq I]

namespace DeletableGenerators

variable (D : DeletableGenerators I G) {K : Subgroup G} [K.Normal]
variable (hK : D.finiteCuts.Invariant K)

def centralSupportJoin (c : ℕ) (hc : centralLayer G c=⊥) :
    (⨁ S : AdmittedSupport I c,D.kernelLocalModule (K:=K) S.val) ≃+ Additive ↥(kernelCentral K) :=
  AddEquiv.ofBijective (DirectSum.coeAddMonoidHom _) (D.centralKernel_isInternal_localSupports hK c hc)

def glueLocalValues (c : ℕ) (hc : centralLayer G c=⊥)
    (values : ∀ S : AdmittedSupport I c,D.kernelLocalModule (K:=K) S.val →+ Additive V) :
    Additive ↥(kernelCentral K)→+Additive V :=
  (DirectSum.toAddMonoid values).comp (D.centralSupportJoin hK c hc).symm.toAddMonoidHom

set_option maxHeartbeats 1000000 in
theorem glueLocalValues_read (c : ℕ) (hc : centralLayer G c=⊥)
    (values : ∀ S : AdmittedSupport I c,D.kernelLocalModule (K:=K) S.val →+ Additive V)
    (S : AdmittedSupport I c) (x : D.kernelLocalModule (K:=K) S.val) :
    D.glueLocalValues hK c hc values x.val=values S x := by
  let A (S : AdmittedSupport I c) := D.kernelLocalModule (K:=K) S.val
  let z := DirectSum.of (fun i=> ↥(A i)) S x
  have hz : DirectSum.coeAddMonoidHom A z=x.val := DirectSum.coeAddMonoidHom_of A S x
  have h : D.centralSupportJoin hK c hc z=x.val := hz
  change DirectSum.toAddMonoid values ((D.centralSupportJoin hK c hc).symm x.val)=_
  rw [←h,AddEquiv.symm_apply_apply,DirectSum.toAddMonoid_of]

def extendLocalOrZero {A : Type v} [AddCommGroup A] (assign : List (A×Additive V)) :
    A→+Additive V :=
  if h : ∃ f : A→+Additive V,∀ x∈assign,f x.1=x.2 then Classical.choose h else 0

theorem extendLocalOrZero_reads {A : Type v} [AddCommGroup A] (assign : List (A×Additive V))
    (h : ∃ f : A→+Additive V,∀ x∈assign,f x.1=x.2) (x : A×Additive V) (hx : x∈assign) :
    extendLocalOrZero assign x.1=x.2 := by
  unfold extendLocalOrZero
  rw [dite_eq_left h]
  exact Classical.choose_spec h x hx

theorem extendLocalOrZero_inconsistent {A : Type v} [AddCommGroup A] (assign : List (A×Additive V))
    (h : ¬ ∃ f : A→+Additive V,∀ x∈assign,f x.1=x.2) :
    extendLocalOrZero assign=0 := by
  exact dite_eq_right h

def mergeLocalAssign (c : ℕ) (hc : centralLayer G c=⊥)
    (assign : ∀ S : AdmittedSupport I c,List (D.kernelLocalModule (K:=K) S.val×Additive V)) :
    kernelCentral K→*V :=
  (D.glueLocalValues hK c hc (fun S=>extendLocalOrZero (assign S))).toMultiplicative

theorem mergeLocalAssign_read (c : ℕ) (hc : centralLayer G c=⊥)
    (assign : ∀ S : AdmittedSupport I c,List (D.kernelLocalModule (K:=K) S.val×Additive V))
    (S : AdmittedSupport I c)
    (h : ∃ f : D.kernelLocalModule (K:=K) S.val →+Additive V,∀ x∈assign S,f x.1=x.2)
    (x : D.kernelLocalModule (K:=K) S.val × Additive V) (hx : x∈assign S) :
    D.mergeLocalAssign hK c hc assign x.1.val=x.2 := by
  change D.glueLocalValues hK c hc (fun S=>extendLocalOrZero (assign S)) x.1.val=x.2
  rw [D.glueLocalValues_read hK c hc _ S x.1]
  exact extendLocalOrZero_reads _ h x hx

end DeletableGenerators
end
end InvariantsUniversality.Deletion

#print axioms InvariantsUniversality.Deletion.DeletableGenerators.mergeLocalAssign_read

@[expose] public section
namespace InvariantsUniversality.Deletion
open scoped commutatorElement
universe u v w t
noncomputable section

variable {I : Type u} {J : Type v} {G : Type w} {H : Type t}
variable [Group G] [Group H] [DecidableEq I] [DecidableEq J]

/-- Presented local relations, filtered to retain only genuine Brunnian words. -/
structure BrunnianBank (D : DeletableGenerators I G) where
  atSupport : Finset I → Set G
  actual : ∀ S x,x∈atSupport S → x∈D.finiteCuts.brunnian S

namespace BrunnianBank

variable {D : DeletableGenerators I G} (W : BrunnianBank D)

def allWords : Set G := {x | ∃ S,x∈W.atSupport S}

def normalKernel : Subgroup G := Subgroup.normalClosure W.allWords

instance normalKernel_normal : W.normalKernel.Normal := by
  unfold normalKernel
  infer_instance

theorem local_mem_kernel {S : Finset I} {x : G} (hx : x∈W.atSupport S) : x∈W.normalKernel :=
  Subgroup.subset_normalClosure ⟨S,hx⟩

theorem normalKernel_deletionInvariant : D.finiteCuts.Invariant W.normalKernel := by
  intro S
  have h : W.normalKernel ≤ W.normalKernel.comap (D.restrict S) := by
    apply Subgroup.normalClosure_le_normal
    rintro x ⟨T,hx⟩
    change D.restrict S x∈W.normalKernel
    rw [D.brunnian_restrict S T x (W.actual T x hx)]
    by_cases he : T⊆S
    · rw [ite_eq_left he]
      exact W.local_mem_kernel hx
    · rw [ite_eq_right he]
      exact W.normalKernel.one_mem
  exact fun x hx=>h hx

variable {E : DeletableGenerators J H} (V : BrunnianBank E)

theorem normalKernel_map_le_of_local (f : G→*H)
    (h : ∀ S x,x∈W.atSupport S → f x∈V.normalKernel) :
    W.normalKernel.map f≤V.normalKernel := by
  apply Subgroup.map_le_iff_le_comap.mpr
  apply Subgroup.normalClosure_le_normal
  rintro x ⟨S,hx⟩
  exact h S x hx

theorem offGuest_support_retract_eq_one (g : H→*G) (S : Finset J) (x : H)
    (hx : x∈E.finiteCuts.brunnian S) (i : J) (hi : i∈S) (hKill : g (E.gen i)=1) : g x=1 := by
  have he : g.comp (E.drop i)=g := by
    have hg (j : J) : g ((E.drop i) (E.gen j))=g (E.gen j) := by
      rw [E.readDrop]
      by_cases e : j=i
      · subst j
        rw [ite_eq_left rfl,map_one,hKill]
      · rw [ite_eq_right e]
    have e : (g.comp (E.drop i)).comp E.wordEval=g.comp E.wordEval := by
      apply FreeGroup.ext_hom
      intro j
      simp only [MonoidHom.comp_apply,E.wordEval_gen,hg]
    ext y
    obtain ⟨w,rfl⟩ := E.wordEval_surj y
    exact congrArg (fun l : FreeGroup J→*G=>l w) e
  have hk := ((E.brunnian_iff_actual_single_deletions S x).mp hx).2 i hi
  have e := congrArg (fun f : H→*G=>f x) he
  change g (E.drop i x)=g x at e
  rw [hk,map_one] at e
  exact e.symm

theorem normalKernel_retract_with_unmatchedSupports (g : H→*G) (label : I↪J)
    (hu : ∀ j,j∉Set.range label → g (E.gen j)=1)
    (hm : ∀ S : Finset J, (↑S : Set J) ⊆ Set.range label → ∀ x,x∈V.atSupport S → g x∈W.normalKernel) :
    V.normalKernel.map g≤W.normalKernel := by
  apply V.normalKernel_map_le_of_local W g
  intro S x h
  by_cases hs : (↑S : Set J)⊆Set.range label
  · exact hm S hs x h
  · have he : ∃ j∈S,j∉Set.range label := by simpa [Set.not_subset] using hs
    obtain ⟨i,hi,hOut⟩ := he
    rw [offGuest_support_retract_eq_one g S x (V.actual S x h) i hi (hu i hOut)]
    exact W.normalKernel.one_mem

end BrunnianBank
end
end InvariantsUniversality.Deletion

#print axioms InvariantsUniversality.Deletion.BrunnianBank.normalKernel_retract_with_unmatchedSupports

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
universe u v w
noncomputable section

abbrev Law := Σ n : ℕ, FreeGroup (Fin n)

def Holds (e : Law) (G : Type v) [Group G] : Prop :=
  ∀ a : Fin e.1→G, FreeGroup.lift a e.2=1

def Models (T : Set Law) (G : Type v) [Group G] : Prop :=
  ∀ e∈T,Holds e G

variable {I : Type u} {G : Type v} {H : Type w} [Group G] [Group H]

theorem eval_natural {X : Type u} (a : X→G) (f : G→*H) (w : FreeGroup X) :
    f (FreeGroup.lift a w)=FreeGroup.lift (fun i=>f (a i)) w := by
  have e : f.comp (FreeGroup.lift a)=FreeGroup.lift (fun i=>f (a i)) := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply,FreeGroup.lift_apply_of]
  exact congrArg (fun F : FreeGroup X→*H=>F w) e

theorem Models_of_surjective {T : Set Law} (hT : Models T G) (f : G→*H) (hf : Function.Surjective f) :
    Models T H := by
  intro e he a
  choose b hb using (fun i=>hf (a i))
  have he' : (fun i=>f (b i))=a := funext hb
  rw [←he',←eval_natural b f, hT e he b,map_one]

theorem Models_prod {T : Set Law} (hG : Models T G) (hH : Models T H) : Models T (G×H) := by
  intro e he a
  apply Prod.ext
  · change MonoidHom.fst G H (FreeGroup.lift a e.2)=1
    rw [eval_natural,hG e he]
  · change MonoidHom.snd G H (FreeGroup.lift a e.2)=1
    rw [eval_natural,hH e he]

def lawValues (T : Set Law) (I : Type u) : Set (FreeGroup I) :=
  {w | ∃ e∈T,∃ a : Fin e.1→FreeGroup I,FreeGroup.lift a e.2=w}

def verbalKernel (T : Set Law) (I : Type u) : Subgroup (FreeGroup I) :=
  Subgroup.normalClosure (lawValues T I)

instance verbalKernel_normal (T : Set Law) (I : Type u) : (verbalKernel T I).Normal := by
  unfold verbalKernel
  infer_instance

abbrev RelativelyFree (T : Set Law) (I : Type u) := FreeGroup I⧸verbalKernel T I

def wordQuot (T : Set Law) (I : Type u) : FreeGroup I→*RelativelyFree T I := QuotientGroup.mk' _

def markedGenerator (T : Set Law) (I : Type u) (i : I) : RelativelyFree T I :=
  wordQuot T I (FreeGroup.of i)

theorem relativelyFree_models (T : Set Law) (I : Type u) : Models T (RelativelyFree T I) := by
  intro e h a
  choose b hb using (fun i=>QuotientGroup.mk'_surjective (verbalKernel T I) (a i))
  have eA : (fun i=>wordQuot T I (b i))=a := funext hb
  rw [←eA,←eval_natural b (wordQuot T I)]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨e,h,b,rfl⟩)

theorem verbalKernel_le_eval_ker (T : Set Law) (hT : Models T G) (a : I→G) :
    verbalKernel T I≤(FreeGroup.lift a).ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨e,he,b,rfl⟩
  change FreeGroup.lift a (FreeGroup.lift b e.2)=1
  rw [eval_natural b (FreeGroup.lift a),hT e he]

def liftMarking (T : Set Law) (hT : Models T G) (a : I→G) :
    RelativelyFree T I→*G :=
  QuotientGroup.lift _ (FreeGroup.lift a) (verbalKernel_le_eval_ker T hT a)

theorem liftMarking_word (T : Set Law) (hT : Models T G) (a : I→G) (w : FreeGroup I) :
    liftMarking T hT a (wordQuot T I w)=FreeGroup.lift a w := rfl

theorem liftMarking_gen (T : Set Law) (hT : Models T G) (a : I→G) (i : I) :
    liftMarking T hT a (markedGenerator T I i)=a i :=
  FreeGroup.lift_apply_of

theorem relativelyFree_genTop (T : Set Law) (I : Type u) :
    Subgroup.closure (Set.range (markedGenerator T I))=⊤ := by
  have h := (wordQuot T I).map_closure (Set.range (FreeGroup.of : I→FreeGroup I))
  have hS : Function.Surjective (wordQuot T I) := QuotientGroup.mk'_surjective (verbalKernel T I)
  rw [FreeGroup.closure_range_of,←MonoidHom.range_eq_map,MonoidHom.range_eq_top.mpr hS] at h
  have hR : (wordQuot T I) '' Set.range (FreeGroup.of : I→FreeGroup I) =
      Set.range (markedGenerator T I) := by
    ext x
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,⟨i,rfl⟩,rfl⟩
  exact hR ▸ h.symm

theorem relativelyFree_ext (T : Set Law) (f g : RelativelyFree T I→*G)
    (h : ∀ i,f (markedGenerator T I i)=g (markedGenerator T I i)) : f=g := by
  have e : f.comp (wordQuot T I)=g.comp (wordQuot T I) :=
    FreeGroup.ext_hom _ _ h
  apply MonoidHom.ext
  intro x
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective (verbalKernel T I) x
  exact congrArg (fun F : FreeGroup I→*G=>F w) e

theorem liftMarking_surjective (T : Set Law) (hT : Models T G) (a : I→G)
    (ha : Subgroup.closure (Set.range a)=⊤) :
    Function.Surjective (liftMarking T hT a) := by
  intro x
  obtain ⟨w,hw⟩ := FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr ha x
  exact ⟨wordQuot T I w,hw⟩

def freeDeletable (T : Set Law) (I : Type u) [DecidableEq I] :
    DeletableGenerators I (RelativelyFree T I) where
  gen := markedGenerator T I
  genTop := relativelyFree_genTop T I
  drop i := liftMarking T (relativelyFree_models T I) (fun j=>if j=i then 1 else markedGenerator T I j)
  readDrop _i j := liftMarking_gen _ _ _ j

def relFreeIncluded (T : Set Law) {J : Type v} (e : I↪J) :
    RelativelyFree T I→*RelativelyFree T J :=
  liftMarking T (relativelyFree_models T J) (fun i=>markedGenerator T J (e i))

def relFreeRetracted (T : Set Law) {J : Type v} (e : I↪J) :
    RelativelyFree T J→*RelativelyFree T I := by
  classical
  exact liftMarking T (relativelyFree_models T I)
    (fun j=>if h : j∈Set.range e then markedGenerator T I (Classical.choose h) else 1)

theorem relFreeRetraction_on_image (T : Set Law) {J : Type v} (e : I↪J) (i : I) :
    relFreeRetracted T e (markedGenerator T J (e i))=markedGenerator T I i := by
  unfold relFreeRetracted
  rw [liftMarking_gen,dite_eq_left (show e i∈Set.range e from ⟨i,rfl⟩)]
  exact congrArg (markedGenerator T I) (e.injective (Classical.choose_spec (show e i∈Set.range e from ⟨i,rfl⟩)))

theorem relFreeRetraction_off_image (T : Set Law) {J : Type v} (e : I↪J) (j : J) (h : j∉Set.range e) :
    relFreeRetracted T e (markedGenerator T J j)=1 := by
  unfold relFreeRetracted
  rw [liftMarking_gen,dite_eq_right h]

theorem relFreeRetraction_left_inverse (T : Set Law) {J : Type v} (e : I↪J) :
    Function.LeftInverse (relFreeRetracted T e) (relFreeIncluded T e) := by
  have h : (relFreeRetracted T e).comp (relFreeIncluded T e)=MonoidHom.id (RelativelyFree T I) := by
    apply relativelyFree_ext T
    intro i
    rw [MonoidHom.comp_apply,relFreeIncluded,liftMarking_gen,relFreeRetraction_on_image,MonoidHom.id_apply]
  exact fun x=>congrArg (fun F : RelativelyFree T I→*RelativelyFree T I=>F x) h

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.relativelyFree_models
#print axioms InvariantsUniversality.Deletion.EquationalGroups.relFreeRetraction_left_inverse

@[expose] public section
namespace InvariantsUniversality.Deletion
open scoped commutatorElement
universe u v w
noncomputable section

variable {G : Type u} {H : Type v} {I : Type w} [Group G] [Group H]

def nestedComm : (n : ℕ) → (Fin (n+1)→G) → G
  | 0,x => x 0
  | n+1,x => ⁅nestedComm n (fun i=>x i.castSucc),x (Fin.last (n+1))⁆

theorem nestedComm_map (f : G→*H) (n : ℕ) (x : Fin (n+1)→G) :
    f (nestedComm n x)=nestedComm n (fun i=>f (x i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f ⁅nestedComm n (fun i=>x i.castSucc),x (Fin.last (n+1))⁆ =
      ⁅nestedComm n (fun i=>f (x i.castSucc)),f (x (Fin.last (n+1)))⁆
    rw [map_commutatorElement,ih]

theorem nestedComm_one_of_slot_one (n : ℕ) (x : Fin (n+1)→G) (i : Fin (n+1)) (hi : x i=1) :
    nestedComm n x=1 := by
  induction n with
  | zero =>
    change x 0=1
    simpa only [Fin.eq_zero i] using hi
  | succ n ih =>
    revert hi
    refine Fin.lastCases ?_ (fun j hj=>?_) i
    · intro he
      change ⁅nestedComm n (fun j=>x j.castSucc),x (Fin.last (n+1))⁆ = _
      rw [he,commutatorElement_one_right]
    · change ⁅nestedComm n (fun j=>x j.castSucc),x (Fin.last (n+1))⁆ = _
      rw [ih (fun j=>x j.castSucc) j hj,commutatorElement_one_left]

namespace DeletableGenerators

variable [DecidableEq I] (D : DeletableGenerators I G)

theorem simpleWord_is_nested (n : ℕ) (v : Fin (n+1)→I) :
    D.simpleWord n v=nestedComm n (fun i=>D.gen (v i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ⁅D.simpleWord n (fun i=>v i.castSucc),D.gen (v (Fin.last (n+1)))⁆ =
      ⁅nestedComm n (fun i=>D.gen (v i.castSucc)),D.gen (v (Fin.last (n+1)))⁆
    rw [ih]

def wordSupport {n : ℕ} (v : Fin (n+1)→I) : Finset I := Finset.univ.image v

theorem simpleWord_brunnian (n : ℕ) (v : Fin (n+1)→I) :
    D.simpleWord n v∈D.finiteCuts.brunnian (wordSupport v) := by
  rw [D.brunnian_iff_actual_single_deletions]
  refine ⟨?_,?_⟩
  · have h := D.simpleWord_transfer n v (D.restrict (wordSupport v)) (MonoidHom.id G) (by
      intro i
      have hm : v i∈wordSupport v := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      rw [D.restrict_gen,MonoidHom.id_apply,ite_eq_left hm])
    exact h
  · intro i hi
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
    rw [D.simpleWord_is_nested,nestedComm_map]
    refine nestedComm_one_of_slot_one n _ j ?_
    rw [D.readDrop,ite_eq_left hj]

end DeletableGenerators

namespace EquationalGroups

variable (T : Set Law) {X : Type u} [DecidableEq X] {n : ℕ}

def roleLabel (v : Fin (n+1)→X) : Fin (n+1) ↪ Fin (n+1)×X :=
  ⟨fun i=>(i,v i),fun _ _ h=>congrArg Prod.fst h⟩

def roleWord (v : Fin (n+1)→X) : RelativelyFree T (Fin (n+1)×X) :=
  (freeDeletable T _).simpleWord n (roleLabel v)

def roleSupport (v : Fin (n+1)→X) : Finset (Fin (n+1)×X) :=
  DeletableGenerators.wordSupport (roleLabel v)

theorem same_roles_of_support_le {v w : Fin (n+1)→X} (h : roleSupport v⊆roleSupport w) : v=w := by
  funext i
  have hi : (i,v i)∈roleSupport v := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (h hi)
  have hji : j=i := congrArg Prod.fst hj
  subst j
  exact (congrArg Prod.snd hj).symm

theorem roleWord_brunnian (v : Fin (n+1)→X) :
    roleWord T v∈(freeDeletable T _).finiteCuts.brunnian (roleSupport v) :=
  (freeDeletable T _).simpleWord_brunnian n (roleLabel v)

theorem roleWord_mem_last (v : Fin (n+1)→X) :
    roleWord T v∈centralLayer (RelativelyFree T (Fin (n+1)×X)) n :=
  (freeDeletable T _).simpleWord_mem_layer n (roleLabel v)

def basicWord (n : ℕ) : RelativelyFree T (Fin (n+1)) :=
  (freeDeletable T _).simpleWord n id

theorem roleWord_is_copy (v : Fin (n+1)→X) :
    relFreeIncluded T (roleLabel v) (basicWord T n)=roleWord T v := by
  unfold basicWord roleWord
  rw [DeletableGenerators.simpleWord_is_nested,nestedComm_map,DeletableGenerators.simpleWord_is_nested]
  congr 1

theorem roleWord_ne_one (h : basicWord T n≠1) (v : Fin (n+1)→X) :
    roleWord T v≠1 := by
  rw [←roleWord_is_copy]
  intro hv
  apply h
  apply (relFreeRetraction_left_inverse T (roleLabel v)).injective
  simpa only [map_one] using hv

variable (A : (Fin (n+1)→X)→Bool)

def zeroRelations : Set (RelativelyFree T (Fin (n+1)×X)) :=
  {x | ∃ v,A v=false ∧ roleWord T v=x}

def zeroKernel : Subgroup (RelativelyFree T (Fin (n+1)×X)) :=
  Subgroup.normalClosure (zeroRelations T A)

instance zeroKernel_normal : (zeroKernel T A).Normal := by
  unfold zeroKernel
  infer_instance

theorem zeroKernel_le_last : zeroKernel T A ≤ centralLayer (RelativelyFree T (Fin (n+1)×X)) n := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨v,_,rfl⟩
  exact roleWord_mem_last T v

abbrev TableGuest := RelativelyFree T (Fin (n+1)×X) ⧸ zeroKernel T A

def tableGuestProj : RelativelyFree T (Fin (n+1)×X)→*TableGuest T A := QuotientGroup.mk' _

def tableGuestGen (i : Fin (n+1)) (x : X) : TableGuest T A :=
  tableGuestProj T A (markedGenerator T _ (i,x))

theorem roleWord_survives (h : basicWord T n≠1) (v : Fin (n+1)→X) :
    tableGuestProj T A (roleWord T v)≠1 ↔ A v=true := by
  rw [show tableGuestProj T A (roleWord T v)≠1 ↔ roleWord T v∉zeroKernel T A
    from not_congr (QuotientGroup.eq_one_iff _)]
  cases hA : A v with
  | false =>
    constructor
    · intro hn
      exact (hn (Subgroup.subset_normalClosure ⟨v,hA,rfl⟩)).elim
    · intro hh
      exact (Bool.noConfusion hh : False).elim
  | true =>
    refine ⟨fun _=>rfl,fun _ hn=>?_⟩
    let E := freeDeletable T (Fin (n+1)×X)
    have hc : zeroKernel T A≤(E.restrict (roleSupport v)).ker := by
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨w,hw,rfl⟩
      have hNW : ¬ roleSupport w⊆roleSupport v := by
        intro hWV
        have e := same_roles_of_support_le hWV
        rw [e,hA] at hw
        exact Bool.noConfusion hw
      change E.restrict (roleSupport v) (roleWord T w)=1
      rw [E.brunnian_restrict _ _ _ (roleWord_brunnian T w),ite_eq_right hNW]
    have h' : E.restrict (roleSupport v) (roleWord T v)=1 := hc hn
    exact roleWord_ne_one T h v ((roleWord_brunnian T v).1.symm.trans h')

theorem tableGuest_exact_nested (h : basicWord T n≠1) (v : Fin (n+1)→X) :
    nestedComm n (fun i=>tableGuestGen T A i (v i))≠1 ↔ A v=true := by
  have he : tableGuestProj T A (roleWord T v)=nestedComm n (fun i=>tableGuestGen T A i (v i)) := by
    rw [roleWord,DeletableGenerators.simpleWord_is_nested,nestedComm_map]
    rfl
  rw [←he]
  exact roleWord_survives T A h v

theorem arbitrary_host_reads_roleWord (h : basicWord T n≠1) (f : TableGuest T A→*H)
    (hf : Function.Injective f) (v : Fin (n+1)→X) :
    nestedComm n (fun i=>f (tableGuestGen T A i (v i)))≠1 ↔ A v=true := by
  rw [←nestedComm_map,←map_one f]
  exact (not_congr hf.eq_iff).trans (tableGuest_exact_nested T A h v)

end EquationalGroups
end
end InvariantsUniversality.Deletion

#print axioms InvariantsUniversality.Deletion.EquationalGroups.arbitrary_host_reads_roleWord

@[expose] public section
namespace InvariantsUniversality.Deletion
open scoped commutatorElement
universe u v w
noncomputable section

variable {G : Type u} {H : Type v} [Group G] [Group H]

theorem centralLayer_map_eq_of_surjective (f : G→*H) (hf : Function.Surjective f) (n : ℕ) :
    (centralLayer G n).map f=centralLayer H n := by
  have hTop : (⊤ : Subgroup G).map f=⊤ := (MonoidHom.range_eq_map f).symm.trans (MonoidHom.range_eq_top.mpr hf)
  induction n with
  | zero => exact hTop
  | succ n ih =>
    change ⁅centralLayer G n,(⊤ : Subgroup G)⁆.map f=⁅centralLayer H n,(⊤ : Subgroup H)⁆
    rw [Subgroup.map_commutator,ih,hTop]

theorem lastLayer_le_center (n : ℕ) (h : centralLayer G (n+1)=⊥) :
    centralLayer G n≤Subgroup.center G := by
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro y
  apply Eq.symm
  apply commutatorElement_eq_one_iff_mul_comm.mp
  have hm : ⁅x,y⁆∈centralLayer G (n+1) :=
    Subgroup.commutator_mem_commutator hx (Subgroup.mem_top _)
  rw [h] at hm
  exact hm

theorem center_map_le_of_surjective (f : G→*H) (hf : Function.Surjective f)
    (A : Subgroup G) (hA : A≤Subgroup.center G) :
    A.map f≤Subgroup.center H := by
  rintro _ ⟨x,hx,rfl⟩
  rw [Subgroup.mem_center_iff]
  intro y
  obtain ⟨z,rfl⟩ := hf y
  simpa only [map_mul] using congrArg f (Subgroup.mem_center_iff.mp (hA hx) z)

namespace DeletableGenerators

variable {I : Type w} [DecidableEq I] (D : DeletableGenerators I G)

def mapMarkingEquiv (e : G≃*H) : DeletableGenerators I H where
  gen i := e (D.gen i)
  genTop := by
    have h := e.toMonoidHom.map_closure (Set.range D.gen)
    rw [D.genTop,←MonoidHom.range_eq_map,MonoidHom.range_eq_top.mpr e.surjective] at h
    have hR : e.toMonoidHom '' Set.range D.gen=Set.range (fun i=>e (D.gen i)) := by
      ext x
      constructor
      · rintro ⟨_,⟨i,rfl⟩,rfl⟩
        exact ⟨i,rfl⟩
      · rintro ⟨i,rfl⟩
        exact ⟨_,⟨i,rfl⟩,rfl⟩
    exact hR ▸ h.symm
  drop i := (e.toMonoidHom.comp (D.drop i)).comp e.symm.toMonoidHom
  readDrop i j := by
    change e (D.drop i (e.symm (e (D.gen j))))=_
    rw [MulEquiv.symm_apply_apply,D.readDrop]
    by_cases h : j=i <;> simp [h]

def quotientDrop (K : Subgroup G) [K.Normal] (hK : D.finiteCuts.Invariant K) (i : I) :
    G⧸K→*G⧸K :=
  QuotientGroup.map K K (D.drop i) (by
    intro x hx
    exact ((D.single_invariant_iff_finiteCuts K).mpr hK) i x hx)

def quotientMarking (K : Subgroup G) [K.Normal] (hK : D.finiteCuts.Invariant K) :
    DeletableGenerators I (G⧸K) where
  gen i := QuotientGroup.mk' K (D.gen i)
  genTop := by
    let f := QuotientGroup.mk' K
    have h := f.map_closure (Set.range D.gen)
    rw [D.genTop,←MonoidHom.range_eq_map,MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective K)] at h
    have hR : f '' Set.range D.gen=Set.range (fun i=>f (D.gen i)) := by
      ext x
      constructor
      · rintro ⟨_,⟨i,rfl⟩,rfl⟩
        exact ⟨i,rfl⟩
      · rintro ⟨i,rfl⟩
        exact ⟨_,⟨i,rfl⟩,rfl⟩
    exact hR ▸ h.symm
  drop := D.quotientDrop K hK
  readDrop i j := by
    change QuotientGroup.mk' K (D.drop i (D.gen j))=_
    rw [D.readDrop]
    by_cases h : j=i <;> simp [h]

theorem lowerLayer_quotient_invariant (n : ℕ) : D.finiteCuts.Invariant (centralLayer G n) :=
  fun s x hx=>endo_preserves_layer (D.restrict s) n x hx

end DeletableGenerators

namespace EquationalGroups

variable (T : Set Law) {n : ℕ}

theorem basicWord_survives_exactClass {G : Type u} [Group G] (hG : Models T G)
    (hClass : centralLayer G n≠⊥) : basicWord T n≠1 := by
  classical
  let D := freeDeletable T G
  let f := liftMarking T hG (id : G→G)
  have hf : Function.Surjective f := fun x=>⟨markedGenerator T G x,liftMarking_gen T hG id x⟩
  have hmap := centralLayer_map_eq_of_surjective f hf n
  intro he
  have hLayer : centralLayer (RelativelyFree T G) n=⊥ := by
    rw [D.layer_eq_normalClosure_simpleWords,Subgroup.normalClosure_eq_bot_iff]
    rintro _ ⟨v,rfl⟩
    let g := liftMarking T (relativelyFree_models T G) (fun i=>D.gen (v i))
    have e : g (basicWord T n)=D.simpleWord n v := by
      rw [basicWord,DeletableGenerators.simpleWord_is_nested,nestedComm_map,D.simpleWord_is_nested]
      rfl
    rw [←e,he,map_one]
    rfl
  rw [hLayer,Subgroup.map_bot] at hmap
  exact hClass hmap.symm

def CentralDeletionClass (T : Set Law) (n : ℕ) (G : Type u) [Group G] : Prop :=
  Models T G ∧ ∃ (C : Subgroup G), ∃ (hC : C≤Subgroup.center G),
    let _ : C.Normal := Subgroup.normal_of_le_center hC
    centralLayer (G⧸C) n=⊥ ∧
      ∃ (I : Type u) (d : DecidableEq I), let _ := d; Nonempty (DeletableGenerators I (G⧸C))

variable {X : Type u} [DecidableEq X] (A : (Fin (n+1)→X)→Bool)

theorem tableGuest_models : Models T (TableGuest T A) :=
  Models_of_surjective (relativelyFree_models T _) (tableGuestProj T A) (QuotientGroup.mk'_surjective _)

theorem tableGuest_is_legal (hClass : centralLayer (RelativelyFree T (Fin (n+1)×X)) (n+1)=⊥) :
    CentralDeletionClass T n (TableGuest T A) := by
  let B := RelativelyFree T (Fin (n+1)×X)
  let γ := centralLayer B n
  let p := tableGuestProj T A
  let C := γ.map p
  have hC : C≤Subgroup.center (TableGuest T A) :=
    center_map_le_of_surjective p (QuotientGroup.mk'_surjective _) γ (lastLayer_le_center n hClass)
  let _ : C.Normal := Subgroup.normal_of_le_center hC
  have hK : zeroKernel T A ≤ γ := zeroKernel_le_last T A
  let E : (TableGuest T A)⧸C ≃* B⧸γ :=
    QuotientGroup.quotientQuotientEquivQuotient (zeroKernel T A) γ hK
  have hLayer : centralLayer (B⧸γ) n=⊥ := by
    rw [←centralLayer_map_eq_of_surjective (QuotientGroup.mk' γ) (QuotientGroup.mk'_surjective γ)]
    exact QuotientGroup.map_mk'_self γ
  have hLayer' : centralLayer ((TableGuest T A)⧸C) n=⊥ := by
    rw [←centralLayer_map_eq_of_surjective E.symm.toMonoidHom E.symm.surjective,hLayer,Subgroup.map_bot]
  let M := freeDeletable T (Fin (n+1)×X)
  exact ⟨tableGuest_models T A,C,hC,hLayer',Fin (n+1)×X,inferInstance,
    ⟨(M.quotientMarking γ (M.lowerLayer_quotient_invariant n)).mapMarkingEquiv E.symm⟩⟩

end EquationalGroups
end
end InvariantsUniversality.Deletion

#print axioms InvariantsUniversality.Deletion.EquationalGroups.basicWord_survives_exactClass
#print axioms InvariantsUniversality.Deletion.EquationalGroups.tableGuest_is_legal

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups
open scoped Cardinal
universe u
noncomputable section
open Classical

variable {X : Type u} {T : Set Law}
variable {a b q : Cardinal.{u}} {n : ℕ}

theorem freeWord_card_le (ha : ℵ₀≤a) (hX : Cardinal.mk X≤a) :
    Cardinal.mk (FreeGroup X)≤a := by
  have hS : Function.Surjective (FreeGroup.mk : List (X×Bool)→FreeGroup X) := by
    rintro ⟨w⟩
    exact ⟨w,rfl⟩
  have hB : Cardinal.mk (ULift.{u} Bool)≤a :=
    (Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans ha
  have hE : Cardinal.mk (X×Bool)=Cardinal.mk (X×ULift.{u} Bool) :=
    Cardinal.mk_congr (Equiv.prodCongr (Equiv.refl X) Equiv.ulift.symm)
  exact (Cardinal.mk_le_of_surjective hS).trans ((Cardinal.mk_list_le_max _).trans
    (max_le ha (hE ▸ slot_card_pair ha hX hB)))

theorem relativelyFree_card_le (ha : ℵ₀≤a) (hX : Cardinal.mk X≤a) :
    Cardinal.mk (RelativelyFree T X)≤a :=
  (Cardinal.mk_le_of_surjective (QuotientGroup.mk'_surjective (verbalKernel T X))).trans (freeWord_card_le ha hX)

theorem tableGuest_card_le [DecidableEq X] (A : (Fin (n+1)→X)→Bool) (ha : ℵ₀≤a) (hX : Cardinal.mk X≤a) :
    Cardinal.mk (TableGuest T A)≤a := by
  have hfin : Cardinal.mk (ULift.{u} (Fin (n+1)))≤a :=
    (Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans ha
  have e : Cardinal.mk (Fin (n+1)×X)=Cardinal.mk (ULift.{u} (Fin (n+1))×X) :=
    Cardinal.mk_congr (Equiv.prodCongr Equiv.ulift.symm (Equiv.refl X))
  exact (Cardinal.mk_le_of_surjective (QuotientGroup.mk'_surjective (zeroKernel T A))).trans
    (relativelyFree_card_le ha (e ▸ slot_card_pair ha hfin hX))

def CentralDeletionHostBudget (T : Set Law) (n : ℕ) (a b q : Cardinal.{u}) (internal : Bool) : Prop :=
  ∃ (J : Type u) (H : J→Type u) (GH : ∀ j,Group (H j)),
    let _ := GH
    Cardinal.mk J≤q ∧
      (∀ j,Cardinal.mk (H j)≤b ∧ (internal=true → CentralDeletionClass T n (H j))) ∧
      ∀ (G : Type u) [Group G],Cardinal.mk G≤a → CentralDeletionClass T n G →
        ∃ j,∃ f : G→*H j,Function.Injective f

def rawHostTable {R : Type u} [Group R] (e : R↪Slot b) (n : ℕ) :
    Array (n+1) b Bitslot.{u} :=
  fun v=>⟨decide (nestedComm n (fun i=>Function.invFun e (v i))≠1)⟩

theorem rawHostTable_reads {R : Type u} [Group R] (e : R↪Slot b)
    (A : Array (n+1) a Bitslot.{u}) (hWord : basicWord T n≠1)
    (f : TableGuest T (fun x=>(A x).down)→*R) (hf : Function.Injective f) :
    ArrayReceives A (rawHostTable e n) := by
  let Z := fun v : Fin (n+1)→Slot a=>(A v).down
  let L := fun i x=>e (f (tableGuestGen T Z i x))
  refine ⟨L,?_⟩
  intro v
  have eL : (fun i=>Function.invFun e (L i (v i)))=fun i=>f (tableGuestGen T Z i (v i)) :=
    funext fun i=>Function.leftInverse_invFun e.injective _
  apply ULift.ext
  change decide (nestedComm n (fun i=>Function.invFun e (L i (v i)))≠1)=(A v).down
  rw [eL]
  have h := arbitrary_host_reads_roleWord T Z hWord f hf v
  cases hh : (A v).down with
  | false =>
    have h' : ¬ nestedComm n (fun i=>f (tableGuestGen T Z i (v i)))≠1 := by
      intro h'
      have he := h.mp h'
      change (A v).down=true at he
      rw [hh] at he
      exact Bool.noConfusion he
    exact decide_eq_false h'
  | true => exact decide_eq_true (h.mpr hh)

theorem deletionClass_arbitrary_binary_lower
    (ha : ℵ₀≤a) (hab : a≤b)
    (hBound : ∀ (G : Type u) [Group G], Models T G → centralLayer G (n+1)=⊥)
    (hExact : ∃ (G : Type u) (g : Group G), let _ := g; Models T G ∧ centralLayer G n≠⊥)
    {internal : Bool} (h : CentralDeletionHostBudget T n a b q internal) :
    ArrayNumber (n+1) a b Bitslot.{u}≤q := by
  obtain ⟨G,g,hModel,hClass⟩ := hExact
  let _ := g
  have hb : basicWord T n≠1 := basicWord_survives_exactClass T hModel hClass
  obtain ⟨J,H,GH,hJ,hSize,hCover⟩ := h
  let _ := GH
  let e (j : J) : H j↪Slot b := toOrdinalSlots (hSize j).1
  let bank (j : J) := rawHostTable (e j) n
  have hC : ArrayCover (n+1) a b Bitslot.{u} (Cardinal.mk J) := by
    refine ⟨Set.range bank,Cardinal.mk_range_le,?_⟩
    intro A
    let A' := fun x : Fin (n+1)→Slot a=>(A x).down
    let X' := RelativelyFree T (Fin (n+1)×Slot a)
    have hBound' : centralLayer X' (n+1)=⊥ := hBound X' (relativelyFree_models T _)
    obtain ⟨j,f,hf⟩ := hCover (TableGuest T A') (tableGuest_card_le A' ha (Cardinal.mk_ord_toType a).le)
      (tableGuest_is_legal T A' hBound')
    exact ⟨bank j,⟨j,rfl⟩,rawHostTable_reads (e j) A hb f hf⟩
  exact ((arrayCover_iff_number ha hab _).mp hC).trans hJ

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.deletionClass_arbitrary_binary_lower

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open scoped Cardinal Classical commutatorElement
open Cardinal InvariantsUniversality.BorelTensors InvariantsUniversality.KunenBorel
universe u v
noncomputable section
open Classical

theorem nestedComm_measurable {X : Type v} [MeasurableSpace X] (B : BorelGroupHost.{u})
    (n : ℕ) (a : Fin (n+1)→X→B.carrier) (ha : ∀ i,Measurable (a i)) :
    Measurable (fun x=>nestedComm n (fun i=>a i x)) := by
  induction n with
  | zero => exact ha 0
  | succ n ih =>
    let f := fun x=>nestedComm n (fun i=>a i.castSucc x)
    let g := a (Fin.last (n+1))
    have mf : Measurable f := ih _ (fun i=>ha i.castSucc)
    have mg : Measurable g := ha _
    change Measurable (fun x=>⁅f x,g x⁆)
    simp only [commutatorElement_def]
    have u : Measurable (fun x=>f x*g x) := B.mul_measurable.comp (mf.prodMk mg)
    have ui : Measurable (fun x=>g x*f x) := B.mul_measurable.comp (mg.prodMk mf)
    simpa only [Function.comp_def,mul_inv_rev,mul_assoc] using (B.mul_measurable.comp (u.prodMk (B.inv_measurable.comp ui)))

variable {T : Set Law} {n : ℕ}

theorem deletionClass_kunen_of_Borel_ambient {K : Type u} (hK : ℵ₀≤Cardinal.mk K) (hn : 0<n)
    (hBound : ∀ (G : Type u) [Group G], Models T G → centralLayer G (n+1)=⊥)
    (hExact : ∃ (G : Type u) (g : Group G), let _ := g; Models T G ∧ centralLayer G n≠⊥)
    (B : BorelGroupHost.{u})
    (hB : ∀ (G : Type u) [Group G],Cardinal.mk G≤Cardinal.mk K → CentralDeletionClass T n G →
      ∃ f : G→*B.carrier,Function.Injective f) :
    Kunen K := by
  intro S
  let _ : Infinite K := Cardinal.infinite_iff.mpr hK
  let k₀ : K := Classical.choice inferInstance
  let i₀ : Fin (n+1) := ⟨0,Nat.zero_lt_succ _⟩
  let i₁ : Fin (n+1) := ⟨1,Nat.succ_lt_succ hn⟩
  have h01 : i₀≠i₁ := by intro h; exact (Nat.zero_ne_one (congrArg Fin.val h))
  let A : (Fin (n+1)→K)→Bool := fun t=>decide ((t i₀,t i₁)∈S)
  obtain ⟨G,g,hModel,hClass⟩ := hExact
  let _ := g
  have hWord : basicWord T n≠1 := basicWord_survives_exactClass T hModel hClass
  let F := RelativelyFree T (Fin (n+1)×K)
  have hF : centralLayer F (n+1)=⊥ := hBound F (relativelyFree_models T _)
  obtain ⟨f,hf⟩ := hB (TableGuest T A) (tableGuest_card_le A hK le_rfl) (tableGuest_is_legal T A hF)
  let P : Fin (n+1)→(B.carrier×B.carrier)→B.carrier := fun i p=>
    if i=i₀ then p.1 else if i=i₁ then p.2 else f (tableGuestGen T A i k₀)
  have hP (i : Fin (n+1)) : Measurable (P i) := by
    by_cases h0 : i=i₀
    · simpa [P,h0] using (measurable_fst : Measurable (fun p : B.carrier×B.carrier=>p.1))
    · by_cases h1 : i=i₁
      · simpa [P,h01.symm,h1] using (measurable_snd : Measurable (fun p : B.carrier×B.carrier=>p.2))
      · simp [P,h0,h1]
  let R : Set (B.carrier×B.carrier) := {p | nestedComm n (fun i=>P i p)≠1}
  have hR : MeasurableSet R := ((nestedComm_measurable B n P hP) (measurableSet_singleton 1)).compl
  let L (x : K) := f (tableGuestGen T A i₀ x)
  let U (y : K) := f (tableGuestGen T A i₁ y)
  have e : S={z : K×K | (L z.1,U z.2)∈R} := by
    ext z
    let v : Fin (n+1)→K := fun i=>if i=i₀ then z.1 else if i=i₁ then z.2 else k₀
    have eP : (fun i=>P i (L z.1,U z.2))=fun i=>f (tableGuestGen T A i (v i)) := by
      funext i
      by_cases h0 : i=i₀
      · simp [P,L,v,h0]
      · by_cases h1 : i=i₁
        · simp [P,U,v,h01.symm,h1]
        · simp [P,v,h0,h1]
    change z∈S ↔ nestedComm n (fun i=>P i (L z.1,U z.2))≠1
    rw [eP,arbitrary_host_reads_roleWord T A hWord f hf v]
    change z∈S ↔ decide ((v i₀,v i₁)∈S)=true
    have he0 : v i₀=z.1 := by simp [v]
    have he1 : v i₁=z.2 := by simp [v,h01.symm]
    rw [he0,he1,Prod.eta,decide_eq_true_iff]
  rw [e]
  exact bRectPullback hR L U

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.deletionClass_kunen_of_Borel_ambient

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open Cardinal IU.Root.Ch17.JointGroups
open scoped Cardinal BigOperators
universe u v w
noncomputable section
open Classical

variable {A : Type u} {B : Type v} {J : Type w} [CommGroup A] [CommGroup B]

theorem eval_mul_assign (a b : J→A) (w : FreeGroup J) :
    FreeGroup.lift (fun i=>a i*b i) w=FreeGroup.lift a w*FreeGroup.lift b w := by
  induction w using FreeGroup.induction_on with
  | one => simp only [map_one,mul_one]
  | of i => simp only [FreeGroup.lift_apply_of]
  | inv_of i hi =>
    simp only [map_inv,hi,mul_inv_rev]
    ac_rfl
  | mul x y hx hy =>
    simp only [map_mul,hx,hy]
    ac_rfl

def singleAssign {n : ℕ} (i : Fin n) (a : A) : Fin n→A :=
  fun j=>if j=i then a else 1

def singleEval (e : Law) (i : Fin e.1) : A→*A where
  toFun a := FreeGroup.lift (singleAssign i a) e.2
  map_one' := by
    have h : FreeGroup.lift (singleAssign i (1:A))=(1:FreeGroup (Fin e.1)→*A) := by
      apply FreeGroup.ext_hom
      intro j
      simp [singleAssign]
    rw [h]
    rfl
  map_mul' a b := by
    have h : singleAssign i (a*b)=fun j=>singleAssign i a j*singleAssign i b j := by
      funext j
      by_cases hj : j=i <;> simp [singleAssign,hj]
    rw [h,eval_mul_assign]

theorem singleEval_map (f : A→*B) (e : Law) (i : Fin e.1) (a : A) :
    singleEval e i (f a)=f (singleEval e i a) := by
  change FreeGroup.lift (singleAssign i (f a)) e.2=f (FreeGroup.lift (singleAssign i a) e.2)
  rw [eval_natural]
  have hEq : singleAssign i (f a)=fun j=>f (singleAssign i a j) := by
    funext j
    by_cases h : j=i <;> simp [singleAssign,h]
  rw [hEq]

def abelianLawPart (T : Set Law) (A : Type u) [CommGroup A] : Subgroup A :=
  ⨅ e : T, ⨅ i : Fin e.val.1, (singleEval (A:=A) e.val i).ker

theorem abelianLawPart_read {T : Set Law} (x : A) :
    x∈abelianLawPart T A ↔ ∀ e∈T,∀ i : Fin e.1,singleEval e i x=1 := by
  simp only [abelianLawPart,Subgroup.mem_iInf,MonoidHom.mem_ker]
  exact ⟨fun h e he=>h ⟨e,he⟩,fun h e=>h e.val e.property⟩

theorem eval_prod_of_single (e : Law) (a : Fin e.1→A) :
    FreeGroup.lift a e.2=∏ i, singleEval e i (a i) := by
  have h (S : Finset (Fin e.1)) :
      FreeGroup.lift (fun j=>∏ i∈S,singleAssign i (a i) j) e.2=∏ i∈S,singleEval e i (a i) := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      have E : FreeGroup.lift (fun _ : Fin e.1=>(1:A))=(1:FreeGroup (Fin e.1)→*A) := by
        apply FreeGroup.ext_hom
        intro j
        simp
      rw [E]
      rfl
    | @insert i S hi ih =>
      simp only [Finset.prod_insert hi]
      rw [eval_mul_assign,ih]
      rfl
  have eA : (fun j=>∏ i,singleAssign i (a i) j)=a := by
    funext j
    rw [Finset.prod_eq_single j]
    · simp [singleAssign]
    · intro i _ hi
      simp [singleAssign,hi.symm]
    · intro h
      exact (h (Finset.mem_univ j)).elim
  simpa only [eA] using h Finset.univ

theorem abelianLawPart_models (T : Set Law) (A : Type u) [CommGroup A] :
    Models T (abelianLawPart T A) := by
  intro e he f
  apply Subtype.ext
  have h := eval_natural f (abelianLawPart T A).subtype e.2
  change (abelianLawPart T A).subtype (FreeGroup.lift f e.2)=1
  rw [h,eval_prod_of_single]
  exact Finset.prod_eq_one (fun i _=>(abelianLawPart_read ((f i).val)).mp (f i).property e he i)

theorem abelianLawPart_contains_model (T : Set Law) (hT : Models T A) (f : A→*B) :
    f.range≤abelianLawPart T B := by
  rintro _ ⟨x,rfl⟩
  apply (abelianLawPart_read _).mpr
  intro e he i
  rw [singleEval_map,show singleEval e i x=1 from hT e he (singleAssign i x),map_one]

def abelianDonor (T : Set Law) (a : Cardinal.{u}) :=
  abelianLawPart T (Multiplicative (SmallDivisible a))

theorem abelianDonor_card {a : Cardinal.{u}} (ha : ℵ₀≤a) (T : Set Law) :
    Cardinal.mk (abelianDonor T a)≤a := by
  exact (Cardinal.mk_le_of_injective (Subtype.val_injective :
    Function.Injective (Subtype.val : abelianDonor T a→Multiplicative (SmallDivisible a)))).trans (smallDivisible_card ha).le

theorem abelianDonor_models (T : Set Law) (a : Cardinal.{u}) :
    Models T (abelianDonor T a) :=
  abelianLawPart_models T _

theorem abelianDonor_receives (T : Set Law) {a : Cardinal.{u}} (hA : Cardinal.mk A≤a) (hT : Models T A) :
    ∃ f : A→*abelianDonor T a, Function.Injective f := by
  obtain ⟨f,hf⟩ := embeds_small_divisible (Additive A) hA
  let m : A→*Multiplicative (SmallDivisible a) := f.toMultiplicative
  let g := m.codRestrict (abelianDonor T a) (fun x=>abelianLawPart_contains_model T hT m ⟨x,rfl⟩)
  exact ⟨g,fun _ _ h=>hf (congrArg Subtype.val h)⟩

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.abelianDonor_models
#print axioms InvariantsUniversality.Deletion.EquationalGroups.abelianDonor_receives

@[expose] public section
namespace InvariantsUniversality.Deletion
open Cardinal
open scoped Cardinal commutatorElement Classical
universe u v
noncomputable section
open Classical

variable {I : Type u} {G : Type v} [Group G] [DecidableEq I]

namespace DeletableGenerators
variable (D : DeletableGenerators I G)

abbrev NontrivialIndex := {i : I // D.gen i≠1}

theorem nontrivialGen_injective : Function.Injective (fun i : D.NontrivialIndex=>D.gen i.val) := by
  intro i j h
  by_contra hn
  have hn' : j.val≠i.val := fun e=>hn (Subtype.ext e.symm)
  have e := congrArg (D.drop i.val) h
  change D.drop i.val (D.gen i.val)=D.drop i.val (D.gen j.val) at e
  rw [D.readDrop,D.readDrop,ite_eq_left rfl,ite_eq_right hn'] at e
  exact j.property e.symm

def nontrivialMarking : DeletableGenerators D.NontrivialIndex G where
  gen i := D.gen i.val
  genTop := by
    apply le_antisymm le_top
    rw [←D.genTop,Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    by_cases hi : D.gen i=1
    · rw [hi]
      exact (Subgroup.closure _).one_mem
    · exact Subgroup.subset_closure ⟨⟨i,hi⟩,rfl⟩
  drop i := D.drop i.val
  readDrop i j := by
    rw [D.readDrop]
    by_cases h : j=i
    · subst j; simp
    · rw [ite_eq_right (fun e=>h (Subtype.ext e)),ite_eq_right h]

end DeletableGenerators

namespace EquationalGroups

variable {G' : Type u} [Group G']
variable (T : Set Law) (n : ℕ) (a : Cardinal.{u})

structure PreparedCentralGuest where
  labels : Type u
  eqLabel : DecidableEq labels
  labelBound : Cardinal.mk labels≤a
  presentation : RelativelyFree T labels→* G'
  surjective : Function.Surjective presentation
  lowerKernel : Subgroup (RelativelyFree T labels)
  lowerKernel_normal : lowerKernel.Normal
  deletionInvariant : let _ := eqLabel; (freeDeletable T labels).finiteCuts.Invariant lowerKernel
  lastLayer_le : centralLayer (RelativelyFree T labels) n ≤ lowerKernel
  kernel_le : presentation.ker ≤ lowerKernel
  commutator_le : kernelCommutator lowerKernel ≤ presentation.ker

variable {n a}
variable {C : Subgroup G'} [C.Normal]
variable (D : DeletableGenerators I (G'⧸C))

abbrev ExtendLabels := D.NontrivialIndex ⊕ C

def lowerGen : (ExtendLabels D)→G'⧸C :=
  Sum.elim (fun i=>D.gen i.val) (fun _=>1)

def liftGen : (ExtendLabels D)→G' :=
  Sum.elim (fun i=>Classical.choose (QuotientGroup.mk'_surjective C (D.gen i.val))) Subtype.val

theorem liftGen_read (i : (ExtendLabels D)) : QuotientGroup.mk' C ((liftGen D) i)=(lowerGen D) i := by
  cases i with
  | inl i => exact Classical.choose_spec (QuotientGroup.mk'_surjective C (D.gen i.val))
  | inr i => exact (QuotientGroup.eq_one_iff _).mpr i.property

theorem lowerGen_generates : Subgroup.closure (Set.range (lowerGen D))=⊤ := by
  apply le_antisymm le_top
  rw [←D.nontrivialMarking.genTop,Subgroup.closure_le]
  rintro _ ⟨i,rfl⟩
  exact Subgroup.subset_closure ⟨Sum.inl i,rfl⟩

def lowerMark (hT : Models T G') : RelativelyFree T (ExtendLabels D)→* (G'⧸C) :=
  liftMarking T (Models_of_surjective hT (QuotientGroup.mk' C) (QuotientGroup.mk'_surjective C)) (lowerGen D)

def wholeMark (hT : Models T G') : RelativelyFree T (ExtendLabels D)→* G' :=
  liftMarking T hT (liftGen D)

theorem lowerMark_surjective (hT : Models T G') : Function.Surjective ((lowerMark T D) hT) :=
  liftMarking_surjective T _ _ (lowerGen_generates D)

theorem mark_commutes (hT : Models T G') :
    (QuotientGroup.mk' C).comp ((wholeMark T D) hT)=(lowerMark T D) hT := by
  apply relativelyFree_ext T
  intro i
  rw [MonoidHom.comp_apply,wholeMark,lowerMark,liftMarking_gen,liftMarking_gen,(liftGen_read D)]

theorem wholeMark_surjective (hT : Models T G') : Function.Surjective ((wholeMark T D) hT) := by
  intro x
  obtain ⟨w,hw⟩ := (lowerMark_surjective T D) hT (QuotientGroup.mk' C x)
  let y := (wholeMark T D) hT w
  have he : QuotientGroup.mk' C y=QuotientGroup.mk' C x := by
    change ((QuotientGroup.mk' C).comp ((wholeMark T D) hT)) w=_
    rw [(mark_commutes T D hT)]
    exact hw
  let c := x*y⁻¹
  have hc : c∈C := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' C (x*y⁻¹)=1
    rw [map_mul,map_inv,he,mul_inv_cancel]
  refine ⟨markedGenerator T _ (Sum.inr (⟨c,hc⟩ : C))*w,?_⟩
  rw [map_mul]
  have h : (wholeMark T D) hT (markedGenerator T _ (Sum.inr (⟨c,hc⟩ : C)))=c :=
    liftMarking_gen _ _ _ _
  rw [h]
  change x*y⁻¹*y=x
  rw [mul_assoc,inv_mul_cancel,mul_one]

def lowerDrop (i : (ExtendLabels D)) : (G'⧸C)→*(G'⧸C) :=
  Sum.elim (fun i=>D.drop i.val) (fun _=>MonoidHom.id _) i

theorem lowerDrop_reads (i j : (ExtendLabels D)) :
    (lowerDrop D) i ((lowerGen D) j)=if j=i then 1 else (lowerGen D) j := by
  classical
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change D.drop i.val (D.gen j.val)=if Sum.inl j=Sum.inl i then 1 else D.gen j.val
      rw [D.readDrop]
      by_cases e : j=i
      · subst j; simp
      · simp [e,show j.val≠i.val from fun h=>e (Subtype.ext h)]
    | inr j => simp [lowerDrop,lowerGen]
  | inr i =>
    cases j with
    | inl j => simp [lowerDrop,lowerGen]
    | inr j => simp [lowerDrop,lowerGen]

theorem lift_lowerDrop_commutes (hT : Models T G') (i : (ExtendLabels D)) :
    ((lowerMark T D) hT).comp ((freeDeletable T (ExtendLabels D)).drop i) =
      ((lowerDrop D) i).comp ((lowerMark T D) hT) := by
  classical
  apply relativelyFree_ext T
  intro j
  simp only [MonoidHom.comp_apply]
  change (lowerMark T D) hT (liftMarking T (relativelyFree_models T (ExtendLabels D)) (fun j=>if j=i then 1 else markedGenerator T _ j)
      (markedGenerator T _ j)) = (lowerDrop D) i ((lowerMark T D) hT (markedGenerator T _ j))
  rw [liftMarking_gen,show (lowerMark T D) hT (markedGenerator T _ j)=(lowerGen D) j from liftMarking_gen _ _ _ _,
    (lowerDrop_reads D)]
  by_cases h : j=i <;> simp [h,lowerMark,liftMarking_gen]

theorem lowerMark_ker_invariant (hT : Models T G') :
    (freeDeletable T (ExtendLabels D)).finiteCuts.Invariant ((lowerMark T D) hT).ker := by
  classical
  apply ((freeDeletable T (ExtendLabels D)).single_invariant_iff_finiteCuts _).mp
  intro i x hx
  have he := congrArg (fun f : RelativelyFree T (ExtendLabels D)→*G'⧸C=>f x) ((lift_lowerDrop_commutes T D) hT i)
  change (lowerMark T D) hT ((freeDeletable T (ExtendLabels D)).drop i x) =
    (lowerDrop D) i ((lowerMark T D) hT x) at he
  change (lowerMark T D) hT ((freeDeletable T (ExtendLabels D)).drop i x) = 1
  have hx' : (lowerMark T D) hT x=1 := hx
  rw [he,hx',map_one]

theorem extendLabels_card (ha : ℵ₀≤a) (hg : Cardinal.mk G'≤a) : Cardinal.mk (ExtendLabels D)≤a := by
  have hI : Cardinal.mk D.NontrivialIndex≤a :=
    ((Cardinal.mk_le_of_injective D.nontrivialGen_injective).trans (Cardinal.mk_le_of_surjective (QuotientGroup.mk'_surjective C))).trans hg
  have hC : Cardinal.mk C≤a := (Cardinal.mk_le_of_injective Subtype.val_injective).trans hg
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
  exact (add_le_add hI hC).trans_eq (Cardinal.add_eq_self ha)

def prepareFromCenter (ha : ℵ₀≤a) (hg : Cardinal.mk G'≤a) (hT : Models T G')
    (hC : C≤Subgroup.center G') (hLower : centralLayer (G'⧸C) n=⊥) :
    PreparedCentralGuest T n a (G':=G') := by
  classical
  refine ⟨(ExtendLabels D),inferInstance,(extendLabels_card D) ha hg,(wholeMark T D) hT,(wholeMark_surjective T D) hT,
    ((lowerMark T D) hT).ker,inferInstance,(lowerMark_ker_invariant T D) hT,?_,?_,?_⟩
  · intro x hx
    have he := centralLayer_map_eq_of_surjective ((lowerMark T D) hT) ((lowerMark_surjective T D) hT) n
    rw [hLower] at he
    have h : (lowerMark T D) hT x∈(centralLayer (RelativelyFree T (ExtendLabels D)) n).map ((lowerMark T D) hT) := ⟨_,hx,rfl⟩
    rw [he] at h
    exact h
  · intro x hx
    have h : (wholeMark T D) hT x=1 := hx
    change (lowerMark T D) hT x=1
    rw [←(mark_commutes T D hT),MonoidHom.comp_apply,h,map_one]
  · unfold kernelCommutator
    rw [Subgroup.commutator_le]
    intro x _ y hy
    have hY : ((wholeMark T D) hT) y∈C := by
      apply (QuotientGroup.eq_one_iff _).mp
      change ((QuotientGroup.mk' C).comp ((wholeMark T D) hT)) y=1
      rw [(mark_commutes T D hT)]
      exact hy
    change (wholeMark T D) hT ⁅x,y⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp (hC hY) _)

theorem prepare_guest (ha : ℵ₀≤a) (hg : Cardinal.mk G'≤a) (h : CentralDeletionClass T n G') :
    Nonempty (PreparedCentralGuest T n a (G':=G')) := by
  obtain ⟨hT,C,hC,hLayer,I,di,⟨D⟩⟩ := h
  let _ := di
  let _ : C.Normal := Subgroup.normal_of_le_center hC
  exact ⟨prepareFromCenter T D ha hg hT hC hLayer⟩

end EquationalGroups
end
end InvariantsUniversality.Deletion

#print axioms InvariantsUniversality.Deletion.EquationalGroups.prepare_guest

@[expose] public section
namespace InvariantsUniversality.Deletion.SupportPacking
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups
open scoped Cardinal Classical
universe u
noncomputable section
open Classical

variable {m : ℕ} {a b q : Cardinal.{u}} {X : Type u}

def liftSlot (r : Fin m) (i : Fin (r.val+1)) : Fin m :=
  ⟨i.val,i.isLt.trans_le r.isLt⟩

def padToWidth {I : Type u} (r : Fin m) (xs : Fin (r.val+1)→I) : Fin m→I :=
  fun j=>if h : j.val<r.val+1 then xs ⟨j.val,h⟩ else xs 0

theorem padToWidth_liftSlot {I : Type u} (r : Fin m) (xs : Fin (r.val+1)→I) (i : Fin (r.val+1)) :
    padToWidth r xs (liftSlot r i)=xs i := by
  change (if h : i.val<r.val+1 then xs ⟨i.val,h⟩ else xs 0)=_
  rw [dite_eq_left i.isLt]

theorem padToWidth_apply_map {I J : Type u} (f : I→J) (r : Fin m) (xs : Fin (r.val+1)→I) (i : Fin m) :
    padToWidth r (f ∘ xs) i=f (padToWidth r xs i) := by
  unfold padToWidth
  by_cases h : i.val<r.val+1 <;> simp [h]

abbrev HostLabels (b : Cardinal.{u}) (m : ℕ) := (Fin m→Slot b)×Slot b

theorem hostLabels_card {b : Cardinal.{u}} (hb : ℵ₀≤b) (m : ℕ) : Cardinal.mk (HostLabels b m)≤b :=
  slot_card_pair hb (slot_card_power hb m) (Cardinal.mk_ord_toType b).le

def PackedTable (m : ℕ) (a : Cardinal.{u}) (X : Type u) := ∀ r : Fin m, (Fin (r.val+1)→Slot a)→X

def flattenPacked (f : PackedTable m a X) : Array m a (Fin m→X) :=
  fun x r=>f r (fun i=>x (liftSlot r i))

def unflattenPacked (T : Array m b (Fin m→X)) :
    ∀ r : Fin m,(Fin (r.val+1)→HostLabels b m)→X :=
  fun r x=>T (fun i=>(padToWidth r x i).1 i) r

theorem packed_receive_from_arrayReceive (f : PackedTable m a X) (T : Array m b (Fin m→X))
    (h : ArrayReceives (flattenPacked f) T) (tag : Slot a↪Slot b) :
    ∃ e : Slot a↪HostLabels b m,
      (∀ j,(e j).2=tag j) ∧
      ∀ r xs,unflattenPacked T r (fun i=>e (xs i))=f r xs := by
  obtain ⟨fB,hB⟩ := h
  let e : Slot a↪HostLabels b m :=
    ⟨fun x=>(fun i=>fB i x,tag x),fun _ _ he=>tag.injective (congrArg Prod.snd he)⟩
  refine ⟨e,fun _=>rfl,?_⟩
  intro r xs
  have hE : (fun i=>(padToWidth r (fun j=>e (xs j)) i).1 i)=fun i=>fB i (padToWidth r xs i) := by
    funext i
    rw [show (fun j=>e (xs j))=e ∘ xs from rfl,padToWidth_apply_map]
    rfl
  rw [unflattenPacked,hE,hB]
  change f r (fun i=>padToWidth r xs (liftSlot r i))=f r xs
  congr 1
  funext i
  exact padToWidth_liftSlot r xs i

theorem packedCover_from_binary (hm : 2≤m)
    (ha : ℵ₀≤a) (hab : a≤b) {δ : Cardinal.{u}} (hδ₀ : ℵ₀≤δ) (hδ : δ≤a) (hStable : b^δ=b)
    (hX : Cardinal.mk X≤a) (haδ : a≤2^δ) [Nonempty X]
    (h : ArrayCover m a b Bitslot.{u} q) :
    ∃ S : Set (Array m b (Fin m→X)),Cardinal.mk S≤q ∧
      ∀ (f : PackedTable m a X) (tag : Slot a↪Slot b),
        ∃ T∈S,∃ e : Slot a↪HostLabels b m,
          (∀ j,(e j).2=tag j) ∧ ∀ r xs,unflattenPacked T r (fun i=>e (xs i))=f r xs := by
  have hC : ArrayCover m a b (Fin m→X) q := by
    have hCard : Cardinal.mk (Fin m→X)≤a := by
      rw [Cardinal.mk_arrow,Cardinal.lift_uzero,Cardinal.mk_fin,Cardinal.lift_natCast]
      exact (Cardinal.power_le_power_right hX).trans (Cardinal.power_nat_le ha)
    have h2 : (2 : Cardinal.{u})≤2^δ := by
      have h1 : (1 : Cardinal.{u})≤δ := (Cardinal.one_lt_aleph0.le).trans hδ₀
      calc
        2 = 2^((1 : Cardinal.{u})) := (Cardinal.power_one _).symm
        _ ≤ 2^δ := Cardinal.power_le_power_left (by norm_num : (2:Cardinal.{u})≠0) h1
    have hBig : ArrayCover m a b (Slot (2^δ)) q :=
      (color_pack_bits hm ha (ha.trans hab) hδ hStable h2 le_rfl q).mpr h
    have hR : Nonempty (Fin m→X) := inferInstance
    exact array_palette_embedding (toOrdinalSlots (hCard.trans haδ)) q hBig
  obtain ⟨S,hS,hCov⟩ := hC
  refine ⟨S,hS,?_⟩
  intro f tag
  obtain ⟨T,hT,hRec⟩ := hCov (flattenPacked f)
  exact ⟨T,hT,packed_receive_from_arrayReceive f T hRec tag⟩

end
end InvariantsUniversality.Deletion.SupportPacking

#print axioms InvariantsUniversality.Deletion.SupportPacking.packedCover_from_binary

@[expose] public section
namespace InvariantsUniversality.Deletion
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups EquationalGroups SupportPacking
open scoped Cardinal
universe u v
noncomputable section
open Classical

variable {I : Type u} {J : Type v}

theorem sorted_support_map [LinearOrder I] [LinearOrder J] (e : I↪o J)
    (S : Finset I) {r : ℕ} (h : S.card=r) :
    (S.map e.toEmbedding).orderEmbOfFin (by simpa using h) = (S.orderEmbOfFin h).trans e := by
  apply OrderEmbedding.eq_of_range_eq
  rw [Finset.range_orderEmbOfFin]
  ext j
  constructor
  · intro hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨k,hk⟩ := (show i∈Set.range (S.orderEmbOfFin h) by rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hi)
    exact ⟨k,congrArg e hk⟩
  · rintro ⟨k,rfl⟩
    exact Finset.mem_map.mpr ⟨S.orderEmbOfFin h k,Finset.orderEmbOfFin_mem _ _ _,rfl⟩

variable {b : Cardinal.{u}} {m : ℕ}

def hostTie (hb : ℵ₀≤b) : HostLabels b m↪Slot b :=
  toOrdinalSlots (hostLabels_card hb m)

def hostLexKey (hb : ℵ₀≤b) : HostLabels b m↪(Slot b ×ₗ Slot b) :=
  ⟨fun x=>toLex (x.2,hostTie hb x),fun _ _ h=> (hostTie hb).injective (congrArg (fun p=>(ofLex p).2) h)⟩

@[ext] structure OrderedHostLabel (b : Cardinal.{u}) (m : ℕ) where
  val : HostLabels b m

instance orderedHostLabelOrder [Fact (ℵ₀≤b)] : LinearOrder (OrderedHostLabel b m) :=
  LinearOrder.lift' (fun x=>hostLexKey (Fact.out : ℵ₀≤b) x.val)
    (fun _ _ h=>OrderedHostLabel.ext ((hostLexKey _).injective h))

def intoHostOrder {I : Type u} [LinearOrder I] [Fact (ℵ₀≤b)]
    (e : I↪HostLabels b m) (h : StrictMono (fun i=>(e i).2)) :
    I↪o OrderedHostLabel b m :=
  OrderEmbedding.ofStrictMono (fun i=>⟨e i⟩) (by
    intro x y hxy
    change toLex ((e x).2,hostTie (Fact.out : ℵ₀≤b) (e x)) <
      toLex ((e y).2,hostTie (Fact.out : ℵ₀≤b) (e y))
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (h hxy)))

namespace EquationalGroups

variable {X : Type u} {Y : Type v} [DecidableEq Y] (T : Set Law) (e : X↪Y)
variable (S : Finset Y) (hS : Set.range e=(S : Set Y))

include hS in
theorem relFree_comp_retract_is_restrict :
    (relFreeIncluded T e).comp (relFreeRetracted T e)=(freeDeletable T Y).restrict S := by
  apply relativelyFree_ext T
  intro j
  rw [MonoidHom.comp_apply,show markedGenerator T Y j=(freeDeletable T Y).gen j from rfl,
    (freeDeletable T Y).restrict_gen]
  by_cases hj : j∈S
  · have h : j∈Set.range e := by simpa only [hS,Finset.mem_coe] using hj
    obtain ⟨i,rfl⟩ := h
    rw [ite_eq_left hj]
    change relFreeIncluded T e (relFreeRetracted T e (markedGenerator T Y (e i)))=markedGenerator T Y (e i)
    rw [relFreeRetraction_on_image]
    rfl
  · have h : j∉Set.range e := by simpa only [hS,Finset.mem_coe] using hj
    rw [ite_eq_right hj]
    change relFreeIncluded T e (relFreeRetracted T e (markedGenerator T Y j))=1
    rw [relFreeRetraction_off_image T e j h,map_one]

include hS in
theorem relFree_range_eq_retained :
    (relFreeIncluded T e).range=((freeDeletable T Y).restrict S).range := by
  ext y
  have he := relFree_comp_retract_is_restrict T e S hS
  rw [←he]
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨relFreeIncluded T e x,?_⟩
    change relFreeIncluded T e (relFreeRetracted T e (relFreeIncluded T e x))=_
    rw [relFreeRetraction_left_inverse T e x]
  · rintro ⟨x,rfl⟩
    exact ⟨relFreeRetracted T e x,rfl⟩

end EquationalGroups
end
end InvariantsUniversality.Deletion

#print axioms InvariantsUniversality.Deletion.sorted_support_map
#print axioms InvariantsUniversality.Deletion.EquationalGroups.relFree_range_eq_retained

@[expose] public section
namespace InvariantsUniversality.Deletion
open scoped Cardinal Classical
universe u v
noncomputable section
open Classical

variable {I : Type u} {G : Type v} [Group G] [DecidableEq I]
variable {D : DeletableGenerators I G}

namespace BrunnianBank
variable (W : BrunnianBank D)

abbrev CenterImage := kernelCentral W.normalKernel

def namedAt (S : Finset I) : Set W.CenterImage :=
  {a | ∃ x,∃ hx : x∈W.atSupport S,kernelElem W.normalKernel x (W.local_mem_kernel hx)=a}

def centerNames : Set W.CenterImage :=
  {a | ∃ S,a∈W.namedAt S}

theorem namedAt_mem_localCentral (S : Finset I) :
    W.namedAt S ⊆ D.localCentral (K:=W.normalKernel) S := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨⟨x,W.local_mem_kernel hx⟩,W.actual S x hx,rfl⟩

theorem centerNames_closure_top : Subgroup.closure W.centerNames=⊤ := by
  let L := Subgroup.closure W.centerNames
  let A := kernelCentral W.normalKernel
  have hL : L.map A.subtype≤Subgroup.center (KernelAmbient W.normalKernel) := by
    rintro _ ⟨x,_,rfl⟩
    exact kernelCentral_le_center W.normalKernel x.property
  let _ : (L.map A.subtype).Normal := Subgroup.normal_of_le_center hL
  have h : W.normalKernel ≤ (L.map A.subtype).comap (kernelAmbientMap W.normalKernel) := by
    apply Subgroup.normalClosure_le_normal
    rintro x ⟨S,hx⟩
    exact ⟨kernelElem W.normalKernel x (W.local_mem_kernel hx),
      Subgroup.subset_closure ⟨S,x,hx,rfl⟩,rfl⟩
  apply le_antisymm le_top
  rintro ⟨_,⟨x,hx,rfl⟩⟩ _
  obtain ⟨a,ha,he⟩ := h hx
  change kernelElem W.normalKernel x hx∈L
  rw [← (Subtype.ext he : a=kernelElem W.normalKernel x hx)]
  exact ha

theorem localCentral_eq_closure_namedAt (S : Finset I) :
    D.localCentral (K:=W.normalKernel) S=Subgroup.closure (W.namedAt S) := by
  let L := Subgroup.closure (W.namedAt S)
  let f := D.kernelSelector W.normalKernel_deletionInvariant S
  have hL : L≤D.localCentral (K:=W.normalKernel) S := by
    rw [Subgroup.closure_le]
    exact W.namedAt_mem_localCentral S
  have hf : Subgroup.closure W.centerNames≤L.comap f := by
    rw [Subgroup.closure_le]
    rintro x ⟨T,hx⟩
    have he := D.selector_on_localCentral W.normalKernel_deletionInvariant S T x (W.namedAt_mem_localCentral T hx)
    by_cases ht : T=S
    · subst T
      change f x∈L
      rw [show f x=x from he.trans (ite_eq_left rfl)]
      exact Subgroup.subset_closure hx
    · change f x∈L
      rw [show f x=1 from he.trans (ite_eq_right ht)]
      exact L.one_mem
  apply le_antisymm _ hL
  intro x hx
  have h₀ : x∈Subgroup.closure W.centerNames := by rw [W.centerNames_closure_top]; exact Subgroup.mem_top _
  have hx1 : f x=x := (D.selector_on_localCentral W.normalKernel_deletionInvariant S S x hx).trans (ite_eq_left rfl)
  have hx2 : f x∈L := hf h₀
  rwa [hx1] at hx2

end BrunnianBank
end
end InvariantsUniversality.Deletion

#print axioms InvariantsUniversality.Deletion.BrunnianBank.localCentral_eq_closure_namedAt

@[expose] public section
namespace InvariantsUniversality.Deletion
universe u v
noncomputable section
open Classical

variable {I : Type u} {G : Type v} [DecidableEq I] [Group G]

namespace FiniteCuts
variable (D : FiniteCuts I G)

def Supports (S : Finset I) (x : G) : Prop := D.cut S x=x

theorem support_inter {S T : Finset I} {x : G} (hs : D.Supports S x) (ht : D.Supports T x) :
    D.Supports (S∩T) x := by
  change D.cut S x=x at hs
  change D.cut T x=x at ht
  change D.cut (S∩T) x=x
  rw [←D.cutInter,ht,hs]

theorem support_mono {S T : Finset I} (h : S⊆T) {x : G} (hx : D.Supports S x) : D.Supports T x :=
  calc
    D.cut T x=D.cut T (D.cut S x) := congrArg (D.cut T) hx.symm
    _=D.cut S x := D.cut_of_subset h x
    _=x := hx

theorem supports_mul {S T : Finset I} {x y : G} (hx : D.Supports S x) (hy : D.Supports T y) :
    D.Supports (S∪T) (x*y) := by
  have hS (z : I) (hz : z∈S) : z∈S∪T := Finset.mem_union_left _ hz
  have hT (z : I) (hz : z∈T) : z∈S∪T := Finset.mem_union_right _ hz
  change D.cut (S∪T) (x*y)=x*y
  rw [map_mul,D.support_mono hS hx,D.support_mono hT hy]

theorem supports_inv_iff (S : Finset I) (x : G) : D.Supports S x⁻¹ ↔ D.Supports S x := by
  change D.cut S x⁻¹=x⁻¹ ↔ _
  rw [map_inv,inv_inj]
  rfl

theorem supportCard_exists (x : G) : ∃ n,∃ S,S.card=n ∧ D.Supports S x := by
  obtain ⟨S,hS⟩ := D.boundedSupport x
  exact ⟨S.card,S,rfl,hS⟩

def supportCardMin (x : G) : ℕ := Nat.find (D.supportCard_exists x)

def leastSupport (x : G) : Finset I := (Nat.find_spec (D.supportCard_exists x)).choose

theorem leastSupport_has (x : G) : (D.leastSupport x).card=D.supportCardMin x ∧ D.Supports (D.leastSupport x) x :=
  (Nat.find_spec (D.supportCard_exists x)).choose_spec

theorem leastSupport_subset {x : G} {S : Finset I} (hx : D.Supports S x) :
    D.leastSupport x⊆S := by
  let L := D.leastSupport x
  have hL := (D.leastSupport_has x).2
  have hInter := D.support_inter hL hx
  have hCard : L.card≤(L∩S).card :=
    (D.leastSupport_has x).1.trans_le (Nat.find_min' (D.supportCard_exists x) ⟨L∩S,rfl,hInter⟩)
  have he : L∩S=L := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hCard
  change L⊆S
  exact he ▸ (Finset.inter_subset_right : L∩S⊆S)

theorem leastSupport_eq_iff_single_erasures (S : Finset I) (x : G) :
    D.leastSupport x=S ↔ D.Supports S x ∧ ∀ i∈S,¬ D.Supports (S.erase i) x := by
  constructor
  · intro h
    refine ⟨h ▸ (D.leastSupport_has x).2,?_⟩
    intro i hi he
    have hsub := D.leastSupport_subset he
    rw [h] at hsub
    exact (Finset.notMem_erase i S) (hsub hi)
  · rintro ⟨hx,hErase⟩
    apply Finset.Subset.antisymm (D.leastSupport_subset hx)
    intro i hi
    by_contra hh
    have hsmall : D.leastSupport x⊆S.erase i := fun a ha=>
      Finset.mem_erase.mpr ⟨fun e=>hh (e ▸ ha),(D.leastSupport_subset hx) ha⟩
    exact (hErase i hi) (D.support_mono hsmall (D.leastSupport_has x).2)

theorem leastSupport_mul_subset (x y : G) :
    D.leastSupport (x*y)⊆D.leastSupport x ∪ D.leastSupport y :=
  D.leastSupport_subset (D.supports_mul (D.leastSupport_has x).2 (D.leastSupport_has y).2)

theorem leastSupport_inv (x : G) : D.leastSupport x⁻¹=D.leastSupport x :=
  Finset.Subset.antisymm (D.leastSupport_subset ((D.supports_inv_iff _ _).mpr (D.leastSupport_has x).2))
    (D.leastSupport_subset ((D.supports_inv_iff _ _).mp (D.leastSupport_has x⁻¹).2))

structure CountableWords where
  word : Finset I→ℕ→G
  word_supported : ∀ S i,D.Supports S (word S i)
  word_surjective : ∀ S x,D.Supports S x → ∃ i,word S i=x

variable (W : D.CountableWords)

def minWord (x : G) : ℕ :=
  Nat.find (W.word_surjective _ x (D.leastSupport_has x).2)

theorem minWord_read (x : G) : W.word (D.leastSupport x) (D.minWord W x)=x :=
  Nat.find_spec (W.word_surjective _ x (D.leastSupport_has x).2)

def IsCanonical (z : Finset I×ℕ) : Prop :=
  let x := W.word z.1 z.2
  (∀ i∈z.1,¬ D.Supports (z.1.erase i) x) ∧ ∀ n<z.2,W.word z.1 n≠x

def canonicalWord (x : G) : {z : Finset I×ℕ // D.IsCanonical W z} := by
  refine ⟨(D.leastSupport x,D.minWord W x),?_⟩
  change (∀ i∈D.leastSupport x,¬ D.Supports ((D.leastSupport x).erase i) (W.word (D.leastSupport x) (D.minWord W x))) ∧
    (∀ j<D.minWord W x, W.word (D.leastSupport x) j≠W.word (D.leastSupport x) (D.minWord W x))
  rw [D.minWord_read W x]
  exact ⟨((D.leastSupport_eq_iff_single_erasures _ x).mp rfl).2,
    fun j hj=>Nat.find_min (W.word_surjective _ x (D.leastSupport_has x).2) hj⟩

def canonicalWordEquiv : G ≃ {z : Finset I×ℕ // D.IsCanonical W z} where
  toFun := D.canonicalWord W
  invFun z := W.word z.val.1 z.val.2
  left_inv x := D.minWord_read W x
  right_inv z := by
    obtain ⟨⟨S,k⟩,hz⟩ := z
    let x := W.word S k
    have hS : D.leastSupport x=S :=
      (D.leastSupport_eq_iff_single_erasures S x).mpr ⟨W.word_supported S k,hz.1⟩
    have hMin : D.minWord W x=k := by
      apply le_antisymm
      · unfold minWord
        exact Nat.find_min' _ (by rw [hS])
      · by_contra h
        have he := D.minWord_read W x
        rw [hS] at he
        exact hz.2 _ (Nat.lt_of_not_ge h) he
    apply Subtype.ext
    exact Prod.ext hS hMin

end FiniteCuts
end
end InvariantsUniversality.Deletion

#print axioms InvariantsUniversality.Deletion.FiniteCuts.canonicalWordEquiv

@[expose] public section
namespace InvariantsUniversality.Deletion
open scoped commutatorElement CentralPushout
open CentralPushout
universe u v w t
noncomputable section
open Classical

variable {I : Type u} {J : Type v} {G : Type w} {H : Type t}
variable [Group G] [Group H] [DecidableEq I] [DecidableEq J]

def kernelImageMap (K : Subgroup G) (L : Subgroup H) [K.Normal] [L.Normal]
    (f : G→*H) (hf : K.map f≤L) : kernelCentral K→*kernelCentral L :=
  ((kernelAmbientMapOf f K L hf).comp (kernelCentral K).subtype).codRestrict (kernelCentral L) (by
    rintro ⟨_,⟨x,hx,rfl⟩⟩
    exact ⟨f x,hf ⟨x,hx,rfl⟩,rfl⟩)

theorem kernelImageMap_elem (K : Subgroup G) (L : Subgroup H) [K.Normal] [L.Normal]
    (f : G→*H) (hf : K.map f≤L) (x : G) (hx : x∈K) :
    kernelImageMap K L f hf (kernelElem K x hx)=kernelElem L (f x) (hf ⟨x,hx,rfl⟩) := rfl

theorem kernelImageMap_leftInv (K : Subgroup G) (L : Subgroup H) [K.Normal] [L.Normal]
    (f : G→*H) (hf : K.map f≤L) (g : H→*G) (hg : L.map g≤K) (hgf : Function.LeftInverse g f) :
    Function.LeftInverse (kernelImageMap L K g hg) (kernelImageMap K L f hf) := by
  intro x
  apply Subtype.ext
  exact kernelAmbientMapOf_leftInverse f g hgf K L hf hg x.val

namespace BrunnianBank

variable {D : DeletableGenerators I G} {E : DeletableGenerators J H}
variable (W : BrunnianBank D) (V : BrunnianBank E)
variable {P : Type u} [CommGroup P]

theorem agree_centerHom_of_ownNames {p q : W.CenterImage→*P}
    (h : ∀ S x (hx : x∈W.atSupport S),p (kernelElem W.normalKernel x (W.local_mem_kernel hx))=
      q (kernelElem W.normalKernel x (W.local_mem_kernel hx))) : p=q := by
  apply MonoidHom.ext
  intro a
  have ha : a∈Subgroup.closure W.centerNames := W.centerNames_closure_top.symm ▸ Subgroup.mem_top _
  induction ha using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨S,w,hw,rfl⟩ := hx
    exact h S w hw
  | one => rw [map_one,map_one]
  | mul x y _ _ hx hy => rw [map_mul,map_mul,hx,hy]
  | inv x _ hx => rw [map_inv,map_inv,hx]

variable (η : W.CenterImage→*P)
variable (f : G→*H) (g : H→*G)
variable (hf : W.normalKernel.map f≤V.normalKernel) (hg : V.normalKernel.map g≤W.normalKernel)
variable (hgf : Function.LeftInverse g f)

def supportPulledValues (S : Finset J) : E.kernelLocalModule (K:=V.normalKernel) S→+Additive P :=
  (η.comp (kernelImageMap V.normalKernel W.normalKernel g hg)).toAdditive.comp
    (E.kernelLocalModule (K:=V.normalKernel) S).subtype.toAddMonoidHom

theorem glue_agrees_on_sourceKernel (c : ℕ) (hc : centralLayer H c=⊥)
    (assign : ∀ S : AdmittedSupport J c,List (E.kernelLocalModule (K:=V.normalKernel) S.val×Additive P))
    (hMatch : ∀ S x (hx : x∈W.atSupport S),
      ∃ T : AdmittedSupport J c, ∃ y : E.kernelLocalModule (K:=V.normalKernel) T.val,
        y.val=kernelImageMap W.normalKernel V.normalKernel f hf (kernelElem W.normalKernel x (W.local_mem_kernel hx)) ∧
        (y,η (kernelElem W.normalKernel x (W.local_mem_kernel hx)))∈assign T ∧
        ∀ p∈assign T,W.supportPulledValues V η g hg T.val p.1=p.2) :
    (E.mergeLocalAssign V.normalKernel_deletionInvariant c hc assign).comp
      (kernelImageMap W.normalKernel V.normalKernel f hf)=η := by
  apply W.agree_centerHom_of_ownNames
  intro S x hx
  obtain ⟨T,y,he,hm,hLocal⟩ := hMatch S x hx
  change E.mergeLocalAssign V.normalKernel_deletionInvariant c hc assign
      (kernelImageMap W.normalKernel V.normalKernel f hf (kernelElem W.normalKernel x (W.local_mem_kernel hx)))=_
  rw [←he]
  exact E.mergeLocalAssign_read V.normalKernel_deletionInvariant c hc assign T
    ⟨W.supportPulledValues V η g hg T.val,hLocal⟩ _ hm

variable {R : Subgroup G} [R.Normal]

include hgf in
theorem matched_local_tables_give_actual_guest_embedding (c : ℕ) (hc : centralLayer H c=⊥)
    (assign : ∀ S : AdmittedSupport J c,List (E.kernelLocalModule (K:=V.normalKernel) S.val×Additive P))
    (hMatch : ∀ S x (hx : x∈W.atSupport S),
      ∃ T : AdmittedSupport J c, ∃ y : E.kernelLocalModule (K:=V.normalKernel) T.val,
        y.val=kernelImageMap W.normalKernel V.normalKernel f hf (kernelElem W.normalKernel x (W.local_mem_kernel hx)) ∧
        (y,η (kernelElem W.normalKernel x (W.local_mem_kernel hx)))∈assign T ∧
        ∀ p∈assign T,W.supportPulledValues V η g hg T.val p.1=p.2)
    (hZero : ∀ x (hx : x∈W.normalKernel),η (kernelElem W.normalKernel x hx)=1 ↔ x∈R)
    (hR : R≤W.normalKernel) :
    ∃ j : (G⧸R)→*Pushout (kernelCentral V.normalKernel) (E.mergeLocalAssign V.normalKernel_deletionInvariant c hc assign),
      Function.Injective j := by
  let η' := E.mergeLocalAssign V.normalKernel_deletionInvariant c hc assign
  have he := W.glue_agrees_on_sourceKernel V η f g hf hg c hc assign hMatch
  have hη (x : G) (hx : x∈W.normalKernel) :
      η' (kernelElem V.normalKernel (f x) (hf ⟨x,hx,rfl⟩))=1 ↔ x∈R := by
    have hy := congrArg (fun p : W.CenterImage→*P=>p (kernelElem W.normalKernel x hx)) he
    change η' (kernelElem V.normalKernel (f x) (hf ⟨x,hx,rfl⟩))=η (kernelElem W.normalKernel x hx) at hy
    rw [hy]
    exact hZero x hx
  exact ⟨guestEmbedding V.normalKernel η' f g hgf hf hg hη hR,
    guestEmbedding_injective V.normalKernel η' f g hgf hf hg hη hR⟩

end BrunnianBank
end
end InvariantsUniversality.Deletion

#print axioms InvariantsUniversality.Deletion.BrunnianBank.matched_local_tables_give_actual_guest_embedding

@[expose] public section
namespace InvariantsUniversality.Deletion
open Cardinal
open scoped Cardinal Classical
universe u v
noncomputable section
open Classical

variable {I : Type u} {G : Type v} [Group G] [DecidableEq I]

namespace DeletableGenerators

variable (D : DeletableGenerators I G)

def rawMandatoryRows (n : ℕ) (S : Finset I) : Finset (Fin (n+1)→S) :=
  Finset.univ.filter (fun v=>wordSupport (fun i=> (v i : I))=S)

def mandatoryWords (n : ℕ) (S : Finset I) : Finset G :=
  (rawMandatoryRows n S).image (fun v=>D.simpleWord n (fun i=> (v i : I)))

theorem mandatory_wordsBrunnian (n : ℕ) (S : Finset I) (w : G) (hw : w∈D.mandatoryWords n S) :
    w∈D.finiteCuts.brunnian S := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
  have he : wordSupport (fun i=> (v i : I))=S := (Finset.mem_filter.mp hv).2
  let w := D.simpleWord n (fun i=>(v i : I))
  exact Eq.mp (congrArg (fun s=>w∈D.finiteCuts.brunnian s) he) (D.simpleWord_brunnian n _)

theorem mandatory_words_in_layer (n : ℕ) (S : Finset I) (w : G) (hw : w∈D.mandatoryWords n S) :
    w∈centralLayer G n := by
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hw
  exact D.simpleWord_mem_layer n _

theorem every_simpleWord_is_mandatory (n : ℕ) (v : Fin (n+1)→I) :
    D.simpleWord n v∈D.mandatoryWords n (wordSupport v) := by
  let u (i : Fin (n+1)) : wordSupport v := ⟨v i, Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩

theorem wordSupport_nonempty (n : ℕ) (v : Fin (n+1)→I) :
    0<(wordSupport v).card :=
  Finset.card_pos.mpr ⟨v 0,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩

theorem wordSupport_size_le (n : ℕ) (v : Fin (n+1)→I) :
    (wordSupport v).card≤n+1 :=
  (Finset.card_image_le).trans (by rw [Finset.card_univ,Fintype.card_fin])

theorem bank_contains_lastLayer_of_mandatory (n : ℕ) (W : BrunnianBank D)
    (hf : ∀ S,0<S.card → S.card≤n+1 → ∀ w∈D.mandatoryWords n S,w∈W.atSupport S) :
    centralLayer G n≤W.normalKernel := by
  rw [D.layer_eq_normalClosure_simpleWords]
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨v,rfl⟩
  exact W.local_mem_kernel (hf (wordSupport v) (wordSupport_nonempty n v) (wordSupport_size_le n v) _
    (D.every_simpleWord_is_mandatory n v))

end DeletableGenerators

namespace EquationalGroups

variable {G' : Type u} [Group G'] {T : Set Law} {n : ℕ} {a : Cardinal.{u}}

theorem Models_of_injective {A : Type u} {B : Type v} [Group A] [Group B]
    (T : Set Law) (hT : Models T B) (f : A→*B) (hf : Function.Injective f) : Models T A := by
  intro e he x
  apply hf
  rw [eval_natural,hT e he,map_one]

namespace PreparedCentralGuest
variable (P : PreparedCentralGuest T n a (G':=G'))

instance preparedNormal : P.lowerKernel.Normal := P.lowerKernel_normal

def freemarks : @DeletableGenerators P.labels (RelativelyFree T P.labels) P.eqLabel inferInstance :=
  let _ := P.eqLabel
  freeDeletable T P.labels

def imageCentralB : KernelAmbient P.lowerKernel→*G' :=
  QuotientGroup.lift _ P.presentation P.commutator_le

theorem imageCentralB_surj : Function.Surjective P.imageCentralB := by
  intro x
  obtain ⟨w,hw⟩ := P.surjective x
  exact ⟨kernelAmbientMap P.lowerKernel w,hw⟩

def projectedKernel : Subgroup G' :=
  (kernelCentral P.lowerKernel).map P.imageCentralB

theorem projectedKernel_le_center : P.projectedKernel≤Subgroup.center G' :=
  center_map_le_of_surjective P.imageCentralB P.imageCentralB_surj _ (kernelCentral_le_center _)

instance projectedKernel_commGroup : CommGroup ↥P.projectedKernel :=
  { P.projectedKernel.toGroup with
    mul_comm := fun x y=>Subtype.ext ((Subgroup.mem_center_iff.mp (P.projectedKernel_le_center y.property)) x.val) }

def projectedKernelMap : kernelCentral P.lowerKernel→*P.projectedKernel :=
  (P.imageCentralB.comp (kernelCentral P.lowerKernel).subtype).codRestrict P.projectedKernel
    (fun x=>⟨x.val,x.property,rfl⟩)

def donorEmb (ha : Cardinal.mk G'≤a) (hT : Models T G') :
    P.projectedKernel→*abelianDonor T a :=
  Classical.choose (abelianDonor_receives (T:=T)
    ((Cardinal.mk_le_of_injective (Subtype.val_injective : Function.Injective (Subtype.val : P.projectedKernel→G'))).trans ha)
    (Models_of_injective T hT P.projectedKernel.subtype Subtype.val_injective))

theorem donorEmb_injective (ha : Cardinal.mk G'≤a) (hT : Models T G') :
    Function.Injective (P.donorEmb ha hT) :=
  Classical.choose_spec (abelianDonor_receives (T:=T)
    ((Cardinal.mk_le_of_injective (Subtype.val_injective : Function.Injective (Subtype.val : P.projectedKernel→G'))).trans ha)
    (Models_of_injective T hT P.projectedKernel.subtype Subtype.val_injective))

def kernelValueMap (ha : Cardinal.mk G'≤a) (hT : Models T G') :
    kernelCentral P.lowerKernel→*abelianDonor T a :=
  (P.donorEmb ha hT).comp P.projectedKernelMap

theorem kernelValueMap_eq_one_iff (ha : Cardinal.mk G'≤a) (hT : Models T G')
    (x : RelativelyFree T P.labels) (hx : x∈P.lowerKernel) :
    P.kernelValueMap ha hT (kernelElem P.lowerKernel x hx)=1 ↔ x∈P.presentation.ker := by
  change P.donorEmb ha hT (P.projectedKernelMap (kernelElem P.lowerKernel x hx))=1 ↔ _
  rw [←map_one (P.donorEmb ha hT), (P.donorEmb_injective ha hT).eq_iff]
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    exact Subtype.ext h

end PreparedCentralGuest
end EquationalGroups
end
end InvariantsUniversality.Deletion

#print axioms InvariantsUniversality.Deletion.EquationalGroups.PreparedCentralGuest.kernelValueMap_eq_one_iff

@[expose] public section
namespace InvariantsUniversality.Deletion
open Cardinal IU.Root.Packing EquationalGroups CentralPushout
open scoped Cardinal Classical commutatorElement CentralPushout
universe u v
noncomputable section
open Classical

namespace CentralPushout

variable {B : Type u} {D : Type v} [Group B] [CommGroup D]
variable (A : Subgroup B) [Fact (A≤Subgroup.center B)] (η : A→*D)

theorem insertCentral_range_le_center :
    (insertCentral A η).range≤Subgroup.center (Pushout A η) := by
  rintro _ ⟨d,rfl⟩
  rw [Subgroup.mem_center_iff]
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := QuotientGroup.mk'_surjective (centralGraph A η) z
  change mk A η (x,y)*mk A η (1,d)=mk A η (1,d)*mk A η (x,y)
  rw [←map_mul,←map_mul]
  congr 1
  exact Prod.ext ((mul_one x).trans (one_mul x).symm) (mul_comm y d)

instance centralRange_normal : ((insertCentral A η).range).Normal :=
  Subgroup.normal_of_le_center (insertCentral_range_le_center A η)

def pushoutLowerEquiv : ((Pushout A η)⧸(insertCentral A η).range) ≃* (B⧸A) :=
  QuotientGroup.liftEquiv _ (lowerRead_surj A η) (lowerRead_kernel_eq_centralRange A η).symm

end CentralPushout

namespace EquationalGroups

variable (T : Set Law) {I : Type u} [DecidableEq I] {D : Type u} [CommGroup D]
variable (B : BrunnianBank (freeDeletable T I))
variable (η : kernelCentral B.normalKernel→*D)

abbrev BankHost := Pushout (kernelCentral B.normalKernel) η

theorem bankHost_models (hD : Models T D) : Models T (BankHost T B η) := by
  have h1 : Models T (KernelAmbient B.normalKernel) :=
    Models_of_surjective (relativelyFree_models T I) _ (QuotientGroup.mk'_surjective _)
  exact Models_of_surjective (Models_prod h1 hD) _ (QuotientGroup.mk'_surjective _)

theorem bankHost_legal (n : ℕ) (hD : Models T D) (hBank : centralLayer (RelativelyFree T I) n≤B.normalKernel) :
    CentralDeletionClass T n (BankHost T B η) := by
  let K := B.normalKernel
  let A := kernelCentral K
  let C := (insertCentral A η).range
  have hC : C≤Subgroup.center (BankHost T B η) := insertCentral_range_le_center A η
  let _ : C.Normal := Subgroup.normal_of_le_center hC
  let E : ((BankHost T B η)⧸C) ≃* (RelativelyFree T I ⧸ K) :=
    (pushoutLowerEquiv A η).trans (canonicalLowerEquiv K)
  have hL : centralLayer (RelativelyFree T I ⧸ K) n=⊥ := by
    rw [←centralLayer_map_eq_of_surjective (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)]
    exact le_antisymm ((Subgroup.map_mono hBank).trans_eq (QuotientGroup.map_mk'_self K)) bot_le
  have hL' : centralLayer ((BankHost T B η)⧸C) n=⊥ := by
    rw [←centralLayer_map_eq_of_surjective E.symm.toMonoidHom E.symm.surjective,hL,Subgroup.map_bot]
  let M := (freeDeletable T I).quotientMarking K B.normalKernel_deletionInvariant
  exact ⟨bankHost_models T B η hD,C,hC,hL',I,inferInstance,⟨M.mapMarkingEquiv E.symm⟩⟩

theorem bankHost_card {b : Cardinal.{u}} (hb : ℵ₀≤b) (hI : Cardinal.mk I≤b) (hD : Cardinal.mk D≤b) :
    Cardinal.mk (BankHost T B η)≤b := by
  have hQ : Cardinal.mk (KernelAmbient B.normalKernel)≤b :=
    (Cardinal.mk_le_of_surjective (QuotientGroup.mk'_surjective _)).trans (relativelyFree_card_le hb hI)
  exact (Cardinal.mk_le_of_surjective (QuotientGroup.mk'_surjective _)).trans (slot_card_pair hb hQ hD)

end EquationalGroups
end
end InvariantsUniversality.Deletion

#print axioms InvariantsUniversality.Deletion.EquationalGroups.bankHost_legal
#print axioms InvariantsUniversality.Deletion.EquationalGroups.bankHost_card

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open Cardinal IU.Root.Packing
open scoped Cardinal Classical CentralPushout
universe u
noncomputable section
open Classical

variable {T : Set Law} {I D : Type u} [LinearOrder I] [CommGroup D] {n m : ℕ}

abbrev RowPayload (T : Set Law) (D : Type u) (r : ℕ) := List (RelativelyFree T (Fin r) × D)
abbrev PayloadPalette (T : Set Law) (D : Type u) (m : ℕ) := ∀ r : Fin m, RowPayload T D (r.val+1)

def supportArity (S : Finset I) (h : 0<S.card ∧ S.card≤m) : Fin m :=
  ⟨S.card-1,by have h₁ := h.1; have h₂ := h.2; omega⟩

omit [LinearOrder I] in
theorem supportArity_card (S : Finset I) (h : 0<S.card ∧ S.card≤m) :
    S.card=(supportArity S h).val+1 := by
  have hp := h.1
  change S.card=(S.card-1)+1
  omega

def sortedSupport (S : Finset I) (h : 0<S.card ∧ S.card≤m) :
    Fin ((supportArity S h).val+1) ↪o I :=
  S.orderEmbOfFin (supportArity_card S h)

theorem sortedSupport_range (S : Finset I) (h : 0<S.card ∧ S.card≤m) :
    Set.range (sortedSupport S h)=(S : Set I) := Finset.range_orderEmbOfFin S _

theorem finite_relativelyFree_countable (T : Set Law) (r : ℕ) :
    Countable (RelativelyFree T (Fin r)) := by
  apply Cardinal.mk_le_aleph0_iff.mp
  exact relativelyFree_card_le (T:=T) le_rfl (Cardinal.mk_le_aleph0_iff.mpr inferInstance)

theorem payloadPalette_card (T : Set Law) (D : Type u) (m : ℕ) {a : Cardinal.{u}}
    (ha : ℵ₀≤a) (hD : Cardinal.mk D≤a) : Cardinal.mk (PayloadPalette T D m)≤a := by
  have hR (r : Fin m) : Cardinal.mk (RowPayload T D (r.val+1))≤a := by
    let _ := finite_relativelyFree_countable T (r.val+1)
    apply (Cardinal.mk_list_le_max _).trans
    apply max_le ha
    rw [Cardinal.mk_prod,Cardinal.lift_uzero]
    exact (mul_le_mul' ((Cardinal.lift_le_aleph0.mpr
      (Cardinal.mk_le_aleph0_iff.mpr (finite_relativelyFree_countable T (r.val+1)))).trans ha) hD).trans_eq
      (Cardinal.mul_eq_self ha)
  let inj (r : Fin m) := IU.Root.Ch17.JointGroups.toOrdinalSlots (hR r)
  let f : PayloadPalette T D m→(Fin m→Slot a) := fun x r=>inj r (x r)
  have hf : Function.Injective f := fun _ _ he=>funext fun i=>(inj i).injective (congrFun he i)
  exact (Cardinal.mk_le_of_injective hf).trans (slot_card_power ha m)

def decodedRows (T : Set Law) (read : ∀ r : Fin m,(Fin (r.val+1)→I)→PayloadPalette T D m)
    (S : Finset I) (hS : 0<S.card ∧ S.card≤m) : List (RelativelyFree T I×D) :=
  let r := supportArity S hS
  let e := (sortedSupport S hS).toEmbedding
  ((read r e r).map (fun z=>(relFreeIncluded T e z.1,z.2))).filter
    (fun z=>decide (z.1∈(freeDeletable T I).finiteCuts.brunnian S))

def completedRows (T : Set Law) (read : ∀ r : Fin (n+1),(Fin (r.val+1)→I)→PayloadPalette T D (n+1))
    (S : Finset I) : List (RelativelyFree T I×D) :=
  if hS : 0<S.card ∧ S.card≤n+1 then
    let z := decodedRows T read S hS
    z++(((freeDeletable T I).mandatoryWords n S).toList.filter (fun w=>decide (w∉z.map Prod.fst))).map
      (fun w=>(w,1))
  else []

theorem completedRows_actual (T : Set Law) (read : ∀ r : Fin (n+1),(Fin (r.val+1)→I)→PayloadPalette T D (n+1))
    (S : Finset I) (z : RelativelyFree T I×D) (hz : z∈completedRows T read S) :
    z.1∈(freeDeletable T I).finiteCuts.brunnian S := by
  by_cases hS : 0<S.card ∧ S.card≤n+1
  · rw [completedRows,dite_eq_left hS,List.mem_append] at hz
    rcases hz with h|h
    · exact of_decide_eq_true (List.mem_filter.mp h).2
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
      have hW := Finset.mem_toList.mp (List.mem_filter.mp hw).1
      exact (freeDeletable T I).mandatory_wordsBrunnian n S w hW
  · rw [completedRows,dite_eq_right hS] at hz
    exact (List.not_mem_nil hz).elim

def decodedBank (T : Set Law) (read : ∀ r : Fin (n+1),(Fin (r.val+1)→I)→PayloadPalette T D (n+1)) :
    BrunnianBank (freeDeletable T I) where
  atSupport S := {x | ∃ d,(x,d)∈completedRows T read S}
  actual S x := by rintro ⟨d,h⟩; exact completedRows_actual T read S (x,d) h

theorem decodedBank_has_mandatory (T : Set Law) (read : ∀ r : Fin (n+1),(Fin (r.val+1)→I)→PayloadPalette T D (n+1))
    (S : Finset I) (hS : 0<S.card ∧ S.card≤n+1) (w : RelativelyFree T I)
    (hw : w∈(freeDeletable T I).mandatoryWords n S) : w∈(decodedBank T read).atSupport S := by
  let R := decodedRows T read S hS
  change ∃ d,(w,d)∈completedRows T read S
  rw [completedRows,dite_eq_left hS]
  by_cases he : w∈R.map Prod.fst
  · obtain ⟨z,hz,hEq⟩ := List.mem_map.mp he
    exact ⟨z.2,List.mem_append_left _ (by rw [←hEq]; exact hz)⟩
  · refine ⟨1,List.mem_append_right _ (List.mem_map.mpr ⟨w,?_,rfl⟩)⟩
    exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr hw,decide_eq_true he⟩

theorem decodedBank_contains_last (T : Set Law) (read : ∀ r : Fin (n+1),(Fin (r.val+1)→I)→PayloadPalette T D (n+1)) :
    centralLayer (RelativelyFree T I) n ≤ (decodedBank T read).normalKernel :=
  (freeDeletable T I).bank_contains_lastLayer_of_mandatory n (decodedBank T read)
    (fun S hn hc=>decodedBank_has_mandatory T read S ⟨hn,hc⟩)

def decodedRowInModule (T : Set Law)
    (read : ∀ r : Fin (n+1),(Fin (r.val+1)→I)→PayloadPalette T D (n+1))
    (S : AdmittedSupport I (n+1)) (z : {z // z∈completedRows T read S.val}) :
    (freeDeletable T I).kernelLocalModule (K:=(decodedBank T read).normalKernel) S.val × Additive D :=
  let hx := (decodedBank T read).local_mem_kernel (S:=S.val) (x:=z.val.1) ⟨z.val.2,z.property⟩
  (⟨kernelElem (decodedBank T read).normalKernel z.val.1 hx,
      ⟨⟨z.val.1,hx⟩,completedRows_actual T read S.val z.val z.property,rfl⟩⟩,Additive.ofMul z.val.2)

def decodedAssignments (T : Set Law)
    (read : ∀ r : Fin (n+1),(Fin (r.val+1)→I)→PayloadPalette T D (n+1)) (S : AdmittedSupport I (n+1)) :
    List ((freeDeletable T I).kernelLocalModule (K:=(decodedBank T read).normalKernel) S.val × Additive D) :=
  (completedRows T read S.val).attach.map (decodedRowInModule T read S)

def decodedChosenValues (T : Set Law)
    (read : ∀ r : Fin (n+1),(Fin (r.val+1)→I)→PayloadPalette T D (n+1))
    (h : centralLayer (RelativelyFree T I) (n+1)=⊥) :
    kernelCentral (decodedBank T read).normalKernel→*D :=
  (freeDeletable T I).mergeLocalAssign (decodedBank T read).normalKernel_deletionInvariant (n+1) h (decodedAssignments T read)

abbrev NumericalReceiver (T : Set Law)
    (read : ∀ r : Fin (n+1),(Fin (r.val+1)→I)→PayloadPalette T D (n+1))
    (h : centralLayer (RelativelyFree T I) (n+1)=⊥) :=
  BankHost T (decodedBank T read) (decodedChosenValues T read h)

theorem numericalReceiver_legal (T : Set Law)
    (read : ∀ r : Fin (n+1),(Fin (r.val+1)→I)→PayloadPalette T D (n+1))
    (h : centralLayer (RelativelyFree T I) (n+1)=⊥) (hD : Models T D) :
    CentralDeletionClass T n (NumericalReceiver T read h) :=
  bankHost_legal T (decodedBank T read) (decodedChosenValues T read h) n hD (decodedBank_contains_last T read)

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.numericalReceiver_legal

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open scoped Classical
universe u
noncomputable section
open Classical

variable {I V : Type u} [DecidableEq I] [CommGroup V] (T : Set Law) {n:ℕ}
variable (K : Subgroup (RelativelyFree T I)) [K.Normal] (η : kernelCentral K→*V)

def imageSupport {r : ℕ} (e : Fin r↪I) : Finset I := Finset.univ.map e

omit [DecidableEq I] in
theorem imageSupport_range {r : ℕ} (e : Fin r↪I) : Set.range e=(imageSupport e : Set I) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  · intro h
    obtain ⟨i,_,he⟩ := Finset.mem_map.mp h
    exact ⟨i,he⟩

structure LocalPayloadWitness {r : ℕ} (e : Fin r↪I) where
  rows : RowPayload T V r
  wordsLegal : ∀ z∈rows,(relFreeIncluded T e z.1)∈K ⊓ (freeDeletable T I).finiteCuts.brunnian (imageSupport e)
  valuesExact : ∀ z (hz : z∈rows),z.2=η (kernelElem K (relFreeIncluded T e z.1) (wordsLegal z hz).1)
  wordsGenerate : Subgroup.closure {x | ∃ v∈rows,relFreeIncluded T e v.1=x}
    =K ⊓ (freeDeletable T I).finiteCuts.brunnian (imageSupport e)
  mandatoryIncluded : ∀ w∈(freeDeletable T I).mandatoryWords n (imageSupport e),∃ z∈rows,relFreeIncluded T e z.1=w

def genuineLocalPayload {r : ℕ} (e : Fin r↪I)
    (hc : centralLayer (RelativelyFree T I) (n+1)=⊥)
    (hLast : centralLayer (RelativelyFree T I) n≤K) :
    LocalPayloadWitness (n:=n) T K η e := by
  let D := freeDeletable T I
  let S := imageSupport e
  let L := K ⊓ D.finiteCuts.brunnian S
  have hL : L≤(D.restrict S).range := by
    intro x hx
    exact ⟨x,hx.2.1⟩
  have hFg := D.finiteLocalSubgroup_fg (n+1) hc S L hL
  have hGen := (Subgroup.fg_iff L).mp hFg
  let gs := Classical.choose hGen
  have hgs := (Classical.choose_spec hGen).1
  have hfin := (Classical.choose_spec hGen).2
  let roster := hfin.toFinset ∪ D.mandatoryWords n S
  have hR (x : RelativelyFree T I) (hx : x∈roster) : x∈L := by
    rcases Finset.mem_union.mp hx with h|h
    · exact hgs ▸ Subgroup.subset_closure (hfin.mem_toFinset.mp h)
    · exact ⟨hLast (D.mandatory_words_in_layer n S x h),D.mandatory_wordsBrunnian n S x h⟩
  let encode (x : {x // x∈roster}) : RelativelyFree T (Fin r)×V :=
    (relFreeRetracted T e x.val,η (kernelElem K x.val (hR x.val x.property).1))
  have hDecode (x : {x // x∈roster}) : relFreeIncluded T e (encode x).1=x.val := by
    change ((relFreeIncluded T e).comp (relFreeRetracted T e)) x.val=x.val
    rw [relFree_comp_retract_is_restrict T e S (imageSupport_range e)]
    exact (hR x.val x.property).2.1
  let convert (x : {x // x∈roster.toList}) : {x // x∈roster} :=
    ⟨x.val, Finset.mem_toList.mp x.property⟩
  let rows := roster.toList.attach.map (encode ∘ convert)
  have hLegal (z : RelativelyFree T (Fin r)×V) (hz : z∈rows) : relFreeIncluded T e z.1∈L := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    change relFreeIncluded T e (encode (convert x)).1∈L
    rw [hDecode]
    exact hR _ (convert x).property
  have hExact (z : RelativelyFree T (Fin r)×V) (hz : z∈rows) :
      z.2=η (kernelElem K (relFreeIncluded T e z.1) (hLegal z hz).1) := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    change η (kernelElem K x.val (hR x.val (convert x).property).1)=η (kernelElem K (relFreeIncluded T e (encode (convert x)).1) _)
    congr 1
    apply Subtype.ext
    change kernelAmbientMap K (convert x).val=kernelAmbientMap K (relFreeIncluded T e (encode (convert x)).1)
    rw [hDecode]
  have hRows (w : RelativelyFree T I) (hw : w∈roster) : ∃ z∈rows,relFreeIncluded T e z.1=w := by
    let x : {x // x∈roster} := ⟨w,hw⟩
    have hm : x.val∈roster.toList := Finset.mem_toList.mpr hw
    let x' : {x // x∈roster.toList} := ⟨w,hm⟩
    exact ⟨encode x,List.mem_map.mpr ⟨x',List.mem_attach _ _,rfl⟩,hDecode x⟩
  refine ⟨rows,hLegal,hExact,?_,?_⟩
  · apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ ⟨v,hv,rfl⟩
      exact hLegal v hv
    · change L≤_
      rw [←hgs,Subgroup.closure_le]
      intro w hw
      exact Subgroup.subset_closure (hRows _ (Finset.mem_union_left _ (hfin.mem_toFinset.mpr hw)))
  · intro w hw
    exact hRows w (Finset.mem_union_right _ hw)

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.genuineLocalPayload

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open DeletableGenerators
open scoped Classical commutatorElement
universe u v w
noncomputable section
open Classical

variable (T : Set Law) {I : Type u} {J : Type v} {L : Type w}

theorem included_comp (e : I↪J) (f : J↪L) :
    (relFreeIncluded T f).comp (relFreeIncluded T e)=relFreeIncluded T (e.trans f) := by
  apply relativelyFree_ext T
  intro i
  rfl

variable [DecidableEq I] [DecidableEq J] (e : I↪J)

theorem included_restrict (S : Finset I) :
    (relFreeIncluded T e).comp ((freeDeletable T I).restrict S)=
      ((freeDeletable T J).restrict (S.map e)).comp (relFreeIncluded T e) := by
  apply relativelyFree_ext T
  intro i
  change relFreeIncluded T e ((freeDeletable T I).restrict S ((freeDeletable T I).gen i)) =
    (freeDeletable T J).restrict (S.map e) ((freeDeletable T J).gen (e i))
  rw [(freeDeletable T I).restrict_gen,(freeDeletable T J).restrict_gen]
  by_cases hi : i∈S
  · rw [ite_eq_left hi,ite_eq_left (Finset.mem_map.mpr ⟨i,hi,rfl⟩)]
    rfl
  · have he : e i∉S.map e := by
      intro hh
      obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hh
      exact hi (e.injective he ▸ hj)
    rw [ite_eq_right hi,ite_eq_right he,map_one]

theorem included_drop (j : I) :
    (relFreeIncluded T e).comp ((freeDeletable T I).drop j)=
      ((freeDeletable T J).drop (e j)).comp (relFreeIncluded T e) := by
  apply relativelyFree_ext T
  intro i
  change relFreeIncluded T e ((freeDeletable T I).drop j ((freeDeletable T I).gen i)) =
    (freeDeletable T J).drop (e j) ((freeDeletable T J).gen (e i))
  rw [(freeDeletable T I).readDrop,(freeDeletable T J).readDrop]
  by_cases hi : i=j
  · subst i
    rw [ite_eq_left rfl,ite_eq_left rfl,map_one]
  · rw [ite_eq_right hi,ite_eq_right (e.injective.ne hi)]
    rfl

theorem included_brunnian (S : Finset I) (x : RelativelyFree T I)
    (hx : x∈(freeDeletable T I).finiteCuts.brunnian S) :
    relFreeIncluded T e x∈(freeDeletable T J).finiteCuts.brunnian (S.map e) := by
  rw [(freeDeletable T J).brunnian_iff_actual_single_deletions]
  obtain ⟨hRet,hDrop⟩ := ((freeDeletable T I).brunnian_iff_actual_single_deletions _ _).mp hx
  refine ⟨?_,?_⟩
  · have hc := congrArg (fun f : RelativelyFree T I→*RelativelyFree T J => f x) (included_restrict T e S)
    exact hc.symm.trans (congrArg (relFreeIncluded T e) hRet)
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    have hc := congrArg (fun f : RelativelyFree T I→*RelativelyFree T J => f x) (included_drop T e i)
    exact hc.symm.trans (show relFreeIncluded T e ((freeDeletable T I).drop i x)=1 by rw [hDrop i hi,map_one])

theorem included_simpleWord (n : ℕ) (x : Fin (n+1)→I) :
    relFreeIncluded T e ((freeDeletable T I).simpleWord n x)=
      (freeDeletable T J).simpleWord n (e ∘ x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change relFreeIncluded T e ⁅(freeDeletable T I).simpleWord n fun i=>x i.castSucc,(freeDeletable T I).gen (x (Fin.last (n+1)))⁆ =
      ⁅(freeDeletable T J).simpleWord n fun i=>e (x i.castSucc),(freeDeletable T J).gen (e (x (Fin.last (n+1))))⁆
    rw [map_commutatorElement,ih]
    rfl

theorem included_mandatoryWords (n : ℕ) (S : Finset I) (w : RelativelyFree T J) :
    w∈(freeDeletable T J).mandatoryWords n (S.map e) ↔
      ∃ z∈(freeDeletable T I).mandatoryWords n S,relFreeIncluded T e z=w := by
  let _ : DecidableEq (RelativelyFree T I) := Classical.decEq _
  let _ : DecidableEq (RelativelyFree T J) := Classical.decEq _
  have hSup (x : Fin (n+1)→I) : wordSupport (e ∘ x)=(wordSupport x).map e := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_map.mpr ⟨x i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,rfl⟩
    · intro hj
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  symm
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    let y : Fin (n+1)→S.map e := fun i=>⟨e (x i),Finset.mem_map.mpr ⟨x i,(x i).property,rfl⟩⟩
    refine Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · change wordSupport (e ∘ fun i=>(x i : I))=S.map e
      rw [hSup,(Finset.mem_filter.mp hx).2]
    · exact (included_simpleWord T e n _).symm
  · intro hw
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
    let x : Fin (n+1)→S := fun i=>
      ⟨Classical.choose (Finset.mem_map.mp (y i).property),
        (Classical.choose_spec (Finset.mem_map.mp (y i).property)).1⟩
    have hx (i : Fin (n+1)) : e (x i)=y i :=
      (Classical.choose_spec (Finset.mem_map.mp (y i).property)).2
    have he : (e ∘ fun i=>(x i : I))=fun i=>(y i : J) := funext hx
    have hs : wordSupport (fun i=>(x i : I))=S := by
      apply Finset.map_injective e
      rw [←hSup,he,(Finset.mem_filter.mp hy).2]
    refine ⟨(freeDeletable T I).simpleWord n (fun i=>(x i : I)),?_,?_⟩
    · exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,rfl⟩
    · rw [included_simpleWord T e,he]

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.included_brunnian
#print axioms InvariantsUniversality.Deletion.EquationalGroups.included_mandatoryWords

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open scoped Classical
universe u
noncomputable section
open Classical

variable {I J V : Type u} [LinearOrder I] [LinearOrder J] [CommGroup V] (T : Set Law) {n : ℕ}

theorem sortedSupport_under (e : I↪o J) (S : Finset I)
    (h : 0<S.card ∧ S.card≤n+1) :
    (supportArity (S.map e.toEmbedding) (by simpa using h) : Fin (n+1))=supportArity S h := by
  apply Fin.ext
  simp [supportArity]

theorem sortedSupport_map_atArity (e : I↪o J) (S : Finset I)
    (h : 0<S.card ∧ S.card≤n+1) (h' : 0<(S.map e.toEmbedding).card ∧ (S.map e.toEmbedding).card≤n+1)
    (r : Fin (n+1)) (hE : supportArity S h=r) (hE' : supportArity (S.map e.toEmbedding) h'=r) :
    (S.map e.toEmbedding).orderEmbOfFin (hE' ▸ supportArity_card (S.map e.toEmbedding) h') =
      (S.orderEmbOfFin (hE ▸ supportArity_card S h)).trans e := by
  exact sorted_support_map e S _

theorem imageSupport_sorted (S : Finset I) (h : 0<S.card ∧ S.card≤n+1) :
    imageSupport (sortedSupport S h).toEmbedding=S := by
  apply Finset.coe_injective
  exact (imageSupport_range _).symm.trans (sortedSupport_range S h)

variable (K : Subgroup (RelativelyFree T I)) [K.Normal] (η : kernelCentral K→*V)
variable (hc : centralLayer (RelativelyFree T I) (n+1)=⊥)
variable (hLast : centralLayer (RelativelyFree T I) n≤K)

def sourcePayload (S : Finset I) (h : 0<S.card ∧ S.card≤n+1) :
    RowPayload T V ((supportArity S h).val+1) :=
  (genuineLocalPayload T K η (sortedSupport S h).toEmbedding hc hLast).rows

def genuineRows (S : Finset I) : List (RelativelyFree T I×V) :=
  if h : 0<S.card ∧ S.card≤n+1 then
    (sourcePayload T K η hc hLast S h).map
      (fun z=>(relFreeIncluded T (sortedSupport S h).toEmbedding z.1,z.2))
  else []

theorem genuineRows_legal (S : Finset I) (z : RelativelyFree T I×V)
    (hz : z∈genuineRows T K η hc hLast S) :
    ∃ hx : z.1∈K,z.1∈(freeDeletable T I).finiteCuts.brunnian S ∧ z.2=η (kernelElem K z.1 hx) := by
  by_cases h : 0<S.card ∧ S.card≤n+1
  · rw [genuineRows,dite_eq_left h] at hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    let W := genuineLocalPayload T K η (sortedSupport S h).toEmbedding hc hLast
    have hW := W.wordsLegal x hx
    have hBr : relFreeIncluded T (sortedSupport S h).toEmbedding x.1∈
        (freeDeletable T I).finiteCuts.brunnian S :=
      Eq.mp (congrArg (fun S' => relFreeIncluded T (sortedSupport S h).toEmbedding x.1∈
        (freeDeletable T I).finiteCuts.brunnian S') (imageSupport_sorted S h)) hW.2
    exact ⟨hW.1,hBr,W.valuesExact x hx⟩
  · rw [genuineRows,dite_eq_right h] at hz
    exact (List.not_mem_nil hz).elim

theorem genuineRows_generate (S : Finset I) (h : 0<S.card ∧ S.card≤n+1) :
    Subgroup.closure {x | ∃ v, (x,v)∈genuineRows T K η hc hLast S}=
      K ⊓ (freeDeletable T I).finiteCuts.brunnian S := by
  rw [genuineRows,dite_eq_left h]
  let W := genuineLocalPayload T K η (sortedSupport S h).toEmbedding hc hLast
  have hcEq (x : RelativelyFree T I) :
      (∃ v : V, (x,v)∈W.rows.map (fun z=>(relFreeIncluded T (sortedSupport S h).toEmbedding z.1,z.2))) ↔
        ∃ z∈W.rows,relFreeIncluded T (sortedSupport S h).toEmbedding z.1=x := by
    constructor
    · rintro ⟨v,hv⟩
      obtain ⟨z,hz,he⟩ := List.mem_map.mp hv
      exact ⟨z,hz,congrArg Prod.fst he⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.2,List.mem_map.mpr ⟨z,hz,rfl⟩⟩
  have hSet : {x | ∃ v : V, (x,v)∈W.rows.map (fun z=>(relFreeIncluded T (sortedSupport S h).toEmbedding z.1,z.2))}=
      {x | ∃ z∈W.rows,relFreeIncluded T (sortedSupport S h).toEmbedding z.1=x} := Set.ext hcEq
  change Subgroup.closure {x | ∃ v : V, (x,v)∈W.rows.map (fun z=>(relFreeIncluded T (sortedSupport S h).toEmbedding z.1,z.2))}=_
  rw [hSet,W.wordsGenerate,imageSupport_sorted S h]

theorem genuineRows_mandatory (S : Finset I) (h : 0<S.card ∧ S.card≤n+1)
    (x : RelativelyFree T I) (hx : x∈(freeDeletable T I).mandatoryWords n S) :
    ∃ v, (x,v)∈genuineRows T K η hc hLast S := by
  rw [genuineRows,dite_eq_left h]
  let W := genuineLocalPayload T K η (sortedSupport S h).toEmbedding hc hLast
  have hx' : x∈(freeDeletable T I).mandatoryWords n (imageSupport (sortedSupport S h).toEmbedding) :=
    (imageSupport_sorted S h).symm ▸ hx
  obtain ⟨z,hz,hEq⟩ := W.mandatoryIncluded x hx'
  exact ⟨z.2,List.mem_map.mpr ⟨z,hz,Prod.ext hEq rfl⟩⟩

def genuineBank : BrunnianBank (freeDeletable T I) where
  atSupport S := {x | ∃ v,(x,v)∈genuineRows T K η hc hLast S}
  actual S x := by
    rintro ⟨v,hv⟩
    exact (genuineRows_legal T K η hc hLast S (x,v) hv).choose_spec.1

theorem genuineBank_kernel (hK : (freeDeletable T I).finiteCuts.Invariant K) :
    (genuineBank T K η hc hLast).normalKernel=K := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro x ⟨S,v,hv⟩
    exact (genuineRows_legal T K η hc hLast S (x,v) hv).choose
  · suffices h : (freeDeletable T I).finiteCuts.localGenerators K (n+1) ⊆ (genuineBank T K η hc hLast).normalKernel by
      calc
        K = Subgroup.normalClosure ((freeDeletable T I).finiteCuts.localGenerators K (n+1)) :=
          (freeDeletable T I).deletionKernel_generated_by_low_support (n+1) hc K hK
        _ ≤ _ := Subgroup.normalClosure_le_normal h
    rintro x ⟨S,hS,hBound,hKx,hBr⟩
    have hIn : x∈Subgroup.closure {w | ∃ v,(w,v)∈genuineRows T K η hc hLast S} := by
      rw [genuineRows_generate T K η hc hLast S ⟨hS,hBound⟩]
      exact ⟨hKx,hBr⟩
    have hLe : Subgroup.closure {w | ∃ v,(w,v)∈genuineRows T K η hc hLast S}≤
        (genuineBank T K η hc hLast).normalKernel := by
      rw [Subgroup.closure_le]
      exact fun _ hw=>(genuineBank T K η hc hLast).local_mem_kernel (S:=S) hw
    exact hLe hIn

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.genuineBank_kernel

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open scoped Classical
universe u
noncomputable section
open Classical

variable {I J V : Type u} [LinearOrder I] [LinearOrder J] [CommGroup V] (T : Set Law) {n : ℕ}

omit [CommGroup V] in
theorem decodedRows_eq_arity
    (read : ∀ r : Fin (n+1),(Fin (r.val+1)→J)→PayloadPalette T V (n+1))
    (S : Finset J) (h : 0<S.card ∧ S.card≤n+1) (r : Fin (n+1)) (he : supportArity S h=r) :
    decodedRows T read S h=
      let e := (S.orderEmbOfFin (he ▸ supportArity_card S h)).toEmbedding
      ((read r e r).map (fun z=>(relFreeIncluded T e z.1,z.2))).filter
        (fun z=>decide (z.1∈(freeDeletable T J).finiteCuts.brunnian S)) := by
  subst r
  rfl

variable (K : Subgroup (RelativelyFree T I)) [K.Normal] (η : kernelCentral K→*V)
variable (hc : centralLayer (RelativelyFree T I) (n+1)=⊥)
variable (hLast : centralLayer (RelativelyFree T I) n≤K)
variable (read : ∀ r : Fin (n+1),(Fin (r.val+1)→J)→PayloadPalette T V (n+1)) (e : I↪o J)

def rowImage : RelativelyFree T I×V → RelativelyFree T J×V :=
  fun z=>(relFreeIncluded T e.toEmbedding z.1,z.2)

def DecoderMatches : Prop :=
  ∀ S : Finset I, ∀ h : 0<S.card ∧ S.card≤n+1,
    let r := supportArity S h
    read r (fun i=>e (sortedSupport S h i)) r=sourcePayload T K η hc hLast S h

theorem sourceRows_recovered (hMatch : DecoderMatches T K η hc hLast read e)
    (S : Finset I) :
    completedRows T read (S.map e.toEmbedding)=
      (genuineRows T K η hc hLast S).map (rowImage T e) := by
  by_cases h : 0<S.card ∧ S.card≤n+1
  · let R := S.map e.toEmbedding
    have hR : 0<R.card ∧ R.card≤n+1 := by simpa [R] using h
    let r := supportArity S h
    have hre : supportArity R hR=r := sortedSupport_under e S h
    have hac : R.card=r.val+1 := by rw [←hre]; exact supportArity_card R hR
    have hSorted : R.orderEmbOfFin hac=(sortedSupport S h).trans e :=
      sorted_support_map e S (supportArity_card S h)
    rw [show S.map e.toEmbedding=R from rfl,completedRows,dite_eq_left hR]
    have hD : decodedRows T read R hR=(genuineRows T K η hc hLast S).map (rowImage T e) := by
      rw [decodedRows_eq_arity T read R hR r hre,hSorted]
      have hE : read r ((sortedSupport S h).trans e).toEmbedding r=
          sourcePayload T K η hc hLast S h := hMatch S h
      dsimp only
      rw [hE]
      have hRaw :
          (sourcePayload T K η hc hLast S h).map
            (fun z=>(relFreeIncluded T ((sortedSupport S h).trans e).toEmbedding z.1,z.2))=
            (genuineRows T K η hc hLast S).map (rowImage T e) := by
        rw [genuineRows,dite_eq_left h,List.map_map]
        apply List.map_congr_left
        intro z _
        change (relFreeIncluded T ((sortedSupport S h).trans e).toEmbedding z.1,z.2)=
          (relFreeIncluded T e.toEmbedding (relFreeIncluded T (sortedSupport S h).toEmbedding z.1),z.2)
        refine Prod.ext ?_ rfl
        exact (congrArg (fun f : RelativelyFree T (Fin (r.val+1))→*RelativelyFree T J=>f z.1)
          (included_comp T (sortedSupport S h).toEmbedding e.toEmbedding)).symm
      rw [hRaw]
      apply List.filter_eq_self.mpr
      intro z hz
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact decide_eq_true (included_brunnian T e.toEmbedding S x.1
        (genuineRows_legal T K η hc hLast S x hx).choose_spec.1)
    rw [hD]
    have hNil : ((freeDeletable T J).mandatoryWords n R).toList.filter
         (fun w=>decide (w∉((genuineRows T K η hc hLast S).map (rowImage T e)).map Prod.fst))=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro w hw
      have hh := Finset.mem_toList.mp hw
      change w∈(freeDeletable T J).mandatoryWords n (S.map e.toEmbedding) at hh
      obtain ⟨x,hx,rfl⟩ := (included_mandatoryWords T e.toEmbedding n S w).mp hh
      obtain ⟨v,hv⟩ := genuineRows_mandatory T K η hc hLast S h x hx
      have hl : relFreeIncluded T e.toEmbedding x∈((genuineRows T K η hc hLast S).map (rowImage T e)).map Prod.fst :=
        List.mem_map.mpr ⟨rowImage T e (x,v),List.mem_map.mpr ⟨(x,v),hv,rfl⟩,rfl⟩
      intro hn
      exact (of_decide_eq_true hn) hl
    dsimp only
    rw [hNil,List.map_nil,List.append_nil]
  · have hR : ¬(0<(S.map e.toEmbedding).card ∧ (S.map e.toEmbedding).card≤n+1) := by simpa using h
    rw [completedRows,dite_eq_right hR,genuineRows,dite_eq_right h,List.map_nil]

theorem support_map_of_range (U : Finset J) (h : (U : Set J)⊆Set.range e) :
    ∃ S : Finset I,S.map e.toEmbedding=U := by
  refine ⟨U.preimage e e.injective.injOn,?_⟩
  ext j
  constructor
  · intro hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_preimage.mp hi
  · intro hj
    obtain ⟨i,rfl⟩ := h hj
    exact Finset.mem_map.mpr ⟨i,Finset.mem_preimage.mpr hj,rfl⟩

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.sourceRows_recovered

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open scoped Classical CentralPushout
universe u
noncomputable section
open Classical

variable {I J V : Type u} [LinearOrder I] [LinearOrder J] [CommGroup V] (T : Set Law) {n : ℕ}
variable (K : Subgroup (RelativelyFree T I)) [K.Normal] (η : kernelCentral K→*V)
variable (hc : centralLayer (RelativelyFree T I) (n+1)=⊥)
variable (hLast : centralLayer (RelativelyFree T I) n≤K)
variable (read : ∀ r : Fin (n+1),(Fin (r.val+1)→J)→PayloadPalette T V (n+1))
variable (e : I↪o J) (hm : DecoderMatches T K η hc hLast read e)

local notation "W" => genuineBank T K η hc hLast
local notation "B" => decodedBank T read
local notation "f" => relFreeIncluded T e.toEmbedding
local notation "g" => relFreeRetracted T e.toEmbedding

include hm in
theorem decodedKernel_forward : (W).normalKernel.map f≤(B).normalKernel := by
  apply (W).normalKernel_map_le_of_local B f
  rintro S x ⟨v,hv⟩
  apply (B).local_mem_kernel (S:=S.map e.toEmbedding)
  refine ⟨v,?_⟩
  rw [sourceRows_recovered T K η hc hLast read e hm S]
  exact List.mem_map.mpr ⟨(x,v),hv,rfl⟩

include hm in
theorem decodedKernel_backward : (B).normalKernel.map g≤(W).normalKernel := by
  apply (W).normalKernel_retract_with_unmatchedSupports B g e.toEmbedding
  · exact relFreeRetraction_off_image T e.toEmbedding
  · intro U hU x hx
    have hU' : (U : Set J)⊆ Set.range e := hU
    obtain ⟨S,rfl⟩ := support_map_of_range e U hU'
    obtain ⟨v,hv⟩ := hx
    have hv' : (x,v)∈completedRows T read (S.map e.toEmbedding) := hv
    rw [sourceRows_recovered T K η hc hLast read e hm S] at hv'
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hv'
    have hx' : f y.1=x := congrArg Prod.fst he
    rw [←hx',relFreeRetraction_left_inverse]
    exact (W).local_mem_kernel (S:=S) ⟨y.2,hy⟩

variable (hK : (freeDeletable T I).finiteCuts.Invariant K)

def genuineValues : (W).CenterImage→*V :=
  η.comp (kernelImageMap (W).normalKernel K (MonoidHom.id _)
    (fun x hx=>by
      rw [←genuineBank_kernel T K η hc hLast hK]
      obtain ⟨w,hw,rfl⟩ := hx
      exact hw))

theorem genuineValues_elem (x : RelativelyFree T I) (hx : x∈(W).normalKernel) :
    genuineValues T K η hc hLast hK (kernelElem (W).normalKernel x hx)=
      η (kernelElem K x (genuineBank_kernel T K η hc hLast hK ▸ hx)) := rfl

include hm hK in
theorem matched_decoder_preserves_guest
    (hcJ : centralLayer (RelativelyFree T J) (n+1)=⊥)
    (R : Subgroup (RelativelyFree T I)) [R.Normal] (hR : R≤K)
    (hZero : ∀ x (hx : x∈K),η (kernelElem K x hx)=1 ↔ x∈R) :
    ∃ j : (RelativelyFree T I ⧸ R)→*NumericalReceiver T read hcJ,Function.Injective j := by
  let hf := decodedKernel_forward T K η hc hLast read e hm
  let hg := decodedKernel_backward T K η hc hLast read e hm
  let vW := genuineValues T K η hc hLast hK
  refine (W).matched_local_tables_give_actual_guest_embedding B vW f g hf hg
    (relFreeRetraction_left_inverse T e.toEmbedding) (n+1) hcJ (decodedAssignments T read) ?_ ?_ ?_
  · intro S x hx
    obtain ⟨v,hv⟩ := hx
    have hS : 0<S.card ∧ S.card≤n+1 := by
      by_contra hn
      rw [genuineRows,dite_eq_right hn] at hv
      exact List.not_mem_nil hv
    let U : AdmittedSupport J (n+1) := ⟨S.map e.toEmbedding, by simpa using hS⟩
    have hRec := sourceRows_recovered T K η hc hLast read e hm S
    have hRow : (f x,v)∈completedRows T read U.val := by
      rw [show U.val=S.map e.toEmbedding from rfl,hRec]
      exact List.mem_map.mpr ⟨(x,v),hv,rfl⟩
    let z : {z // z∈completedRows T read U.val} := ⟨(f x,v),hRow⟩
    let y := (decodedRowInModule T read U z).1
    have hValue : vW (kernelElem (W).normalKernel x ((W).local_mem_kernel (S:=S) ⟨v,hv⟩))=v :=
      (genuineRows_legal T K η hc hLast S (x,v) hv).choose_spec.2.symm
    refine ⟨U,y,rfl,?_,?_⟩
    · rw [hValue]
      exact List.mem_map.mpr ⟨z,List.mem_attach _ _,rfl⟩
    · intro a ha
      obtain ⟨row,_,hEq⟩ := List.mem_map.mp ha
      rw [←hEq]
      have hIn : row.val∈(genuineRows T K η hc hLast S).map (rowImage T e) :=
        Eq.mp (congrArg (fun (R : List (RelativelyFree T J×V))=>row.val∈R) hRec) row.property
      obtain ⟨j,hj,he⟩ := List.mem_map.mp hIn
      have hp₁ : f j.1=row.val.1 := congrArg Prod.fst he
      have hp₂ : j.2=row.val.2 := congrArg Prod.snd he
      have hBack : g row.val.1=j.1 := by rw [←hp₁,relFreeRetraction_left_inverse]
      let kx := (W).local_mem_kernel (S:=S) (show j.1∈(W).atSupport S from ⟨j.2,hj⟩)
      have hYY := (genuineRows_legal T K η hc hLast S j hj).choose_spec.2
      have hxB : row.val.1∈(B).normalKernel :=
        (B).local_mem_kernel (S:=U.val) ⟨row.val.2,row.property⟩
      have hxW : g row.val.1∈(W).normalKernel := hg ⟨row.val.1,hxB,rfl⟩
      change Additive.ofMul (vW (kernelElem (W).normalKernel (g row.val.1) hxW))=Additive.ofMul row.val.2
      have hElem : kernelElem (W).normalKernel (g row.val.1) hxW=kernelElem (W).normalKernel j.1 kx := by
        apply Subtype.ext
        exact congrArg (kernelAmbientMap (W).normalKernel) hBack
      rw [hElem,←hp₂]
      exact congrArg Additive.ofMul hYY.symm
  · intro x hx
    rw [show vW (kernelElem (W).normalKernel x hx)=
      η (kernelElem K x (genuineBank_kernel T K η hc hLast hK ▸ hx)) from rfl]
    exact hZero x _
  · exact hR.trans_eq (genuineBank_kernel T K η hc hLast hK).symm

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.matched_decoder_preserves_guest

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups SupportPacking
open scoped Cardinal Classical CentralPushout
universe u
noncomputable section
open Classical

variable {I A V : Type u} [DecidableEq I] [CommGroup V] (T : Set Law) {n : ℕ}
variable (K : Subgroup (RelativelyFree T I)) [K.Normal] (η : kernelCentral K→*V)
variable (hc : centralLayer (RelativelyFree T I) (n+1)=⊥)
variable (hLast : centralLayer (RelativelyFree T I) n≤K)

def payloadTable (e : I↪A) (r : Fin (n+1)) (xs : Fin (r.val+1)→A) : PayloadPalette T V (n+1) :=
  let row : RowPayload T V (r.val+1) :=
    if h : ∃ f : Fin (r.val+1)↪I, ∀ i,e (f i)=xs i then
      (genuineLocalPayload T K η (Classical.choose h) hc hLast).rows
    else []
  fun i=>if h : i=r then h.symm ▸ row else []

theorem payloadTable_Read (e : I↪A) (r : Fin (n+1)) (x : Fin (r.val+1)↪I) :
    payloadTable T K η hc hLast e r (fun i=>e (x i)) r=
      (genuineLocalPayload T K η x hc hLast).rows := by
  let F := ∃ f : Fin (r.val+1)↪I, ∀ i,e (f i)=e (x i)
  have hF : F := ⟨x,fun _=>rfl⟩
  have he : Classical.choose hF=x := by
    apply Function.Embedding.ext
    intro i
    exact e.injective (Classical.choose_spec hF i)
  unfold payloadTable
  dsimp only
  rw [dite_eq_left rfl,dite_eq_left hF,he]

variable {a b δ q : Cardinal.{u}}

def packedPayloadRead
    (H : Array (n+1) b (Fin (n+1)→PayloadPalette T V (n+1))) :
    ∀ r : Fin (n+1),(Fin (r.val+1)→OrderedHostLabel b (n+1))→PayloadPalette T V (n+1) :=
  fun r xs=>unflattenPacked H r (fun i=>(xs i).val)

theorem orderedHostLabel_card (hb : ℵ₀≤b) : Cardinal.mk (OrderedHostLabel b (n+1))≤b :=
  (Cardinal.mk_le_of_injective (fun _ _ h=>OrderedHostLabel.ext h)).trans (hostLabels_card hb (n+1))

variable {G : Type u} [Group G]

theorem represented_preparedGuest_embeds (P : PreparedCentralGuest T n a (G':=G))
    (hSize : Cardinal.mk G≤a) (hG : Models T G) (hb : ℵ₀≤b)
    (hBound : ∀ (Y : Type u) [Group Y],Models T Y → centralLayer Y (n+1)=⊥)
    (S : Set (Array (n+1) b (Fin (n+1)→PayloadPalette T (abelianDonor T a) (n+1))))
    (hCover : ∀ (f : PackedTable (n+1) a (PayloadPalette T (abelianDonor T a) (n+1))) (tag : Slot a↪Slot b),
        ∃ H∈S,∃ j : Slot a↪HostLabels b (n+1),
          (∀ p,(j p).2=tag p) ∧ ∀ r xs,unflattenPacked H r (fun i=>j (xs i))=f r xs)
    (tag : Slot a↪Slot b) :
    let _ : Fact (ℵ₀≤b) := ⟨hb⟩
    ∃ H∈S,∃ f : G→*NumericalReceiver T (packedPayloadRead T H)
      (hBound _ (relativelyFree_models T (OrderedHostLabel b (n+1)))), Function.Injective f := by
  let _ : Fact (ℵ₀≤b) := ⟨hb⟩
  let e₀ : P.labels↪Slot a := toOrdinalSlots P.labelBound
  let _ : LinearOrder P.labels := LinearOrder.lift' (tag ∘ e₀) (tag.injective.comp e₀.injective)
  let K := P.lowerKernel
  let D := abelianDonor T a
  let η := P.kernelValueMap hSize hG
  have hc : centralLayer (RelativelyFree T P.labels) (n+1)=⊥ := hBound _ (relativelyFree_models T P.labels)
  let code : PackedTable (n+1) a (PayloadPalette T D (n+1)) :=
    payloadTable T K η hc P.lastLayer_le e₀
  obtain ⟨H,hH,j,hTag,hj⟩ := hCover code tag
  let e : P.labels↪o OrderedHostLabel b (n+1) :=
    intoHostOrder (e₀.trans j) (by
      intro x y hxy
      change (j (e₀ x)).2 < (j (e₀ y)).2
      rw [hTag,hTag]
      exact hxy)
  let read := packedPayloadRead T H
  have hMatch : DecoderMatches T K η hc P.lastLayer_le read e := by
    intro S hS
    let r := supportArity S hS
    let p := (sortedSupport S hS).toEmbedding
    change (unflattenPacked H r (fun i=>j (e₀ (p i)))) r=sourcePayload T K η hc P.lastLayer_le S hS
    rw [hj r (fun i=>e₀ (p i))]
    exact payloadTable_Read T K η hc P.lastLayer_le e₀ r p
  have hK : (freeDeletable T P.labels).finiteCuts.Invariant K := by
    let deq := (inferInstance : DecidableEq P.labels)
    have he : P.eqLabel=deq := Subsingleton.elim _ _
    exact Eq.mp (congrArg (fun E => @FiniteCuts.Invariant _ _ E _
      (@DeletableGenerators.finiteCuts _ _ E _ (@freeDeletable T P.labels E)) K) he) P.deletionInvariant
  have hcJ : centralLayer (RelativelyFree T (OrderedHostLabel b (n+1))) (n+1)=⊥ :=
    hBound _ (relativelyFree_models T _)
  obtain ⟨f,hf⟩ := matched_decoder_preserves_guest T K η hc P.lastLayer_le read e hMatch hK hcJ
    P.presentation.ker P.kernel_le (P.kernelValueMap_eq_one_iff hSize hG)
  let eP := QuotientGroup.quotientKerEquivOfSurjective P.presentation P.surjective
  exact ⟨H,hH,f.comp eP.symm.toMonoidHom,hf.comp eP.symm.injective⟩

theorem deletionClass_internal_binary_upper
    (hn : 1≤n) (hδ₀ : ℵ₀≤δ) (hδ : δ≤a) (haδ : a≤2^δ) (hab : a≤b) (hStable : b^δ=b)
    (hBound : ∀ (Y : Type u) [Group Y],Models T Y → centralLayer Y (n+1)=⊥)
    (hA : ArrayCover (n+1) a b Bitslot.{u} q) : CentralDeletionHostBudget T n a b q true := by
  have ha := hδ₀.trans hδ
  have hb := ha.trans hab
  let _ : Fact (ℵ₀≤b) := ⟨hb⟩
  let D := abelianDonor T a
  have hD := abelianDonor_card ha T
  let _ : Nonempty (PayloadPalette T D (n+1)) := ⟨fun _=>[]⟩
  obtain ⟨S,hS,hCov⟩ := packedCover_from_binary (X:=PayloadPalette T D (n+1))
    (show 2≤n+1 by omega) ha hab hδ₀ hδ hStable (payloadPalette_card T D (n+1) ha hD) haδ hA
  let hc := hBound _ (relativelyFree_models T (OrderedHostLabel b (n+1)))
  let Host (H : S) := NumericalReceiver T (packedPayloadRead T H.val) hc
  refine ⟨S,Host,fun H=>inferInstance,hS,?_,?_⟩
  · intro H
    exact ⟨bankHost_card T _ _ hb (orderedHostLabel_card hb) (hD.trans hab),
      fun _=>numericalReceiver_legal T _ _ (abelianDonor_models T a)⟩
  · intro G _ hSize hG
    obtain ⟨P⟩ := prepare_guest (T:=T) ha hSize hG
    obtain ⟨H,hH,f,hf⟩ := represented_preparedGuest_embeds T P hSize hG.1 hb hBound S hCov
      (toOrdinalSlots ((Cardinal.mk_ord_toType a).le.trans hab))
    exact ⟨⟨H,hH⟩,f,hf⟩

theorem deletionClass_exact_numerical
    (hn : 1≤n) (hδ₀ : ℵ₀≤δ) (hδ : δ≤a) (haδ : a≤2^δ) (hab : a≤b) (hStable : b^δ=b)
    (hBound : ∀ (Y : Type u) [Group Y],Models T Y → centralLayer Y (n+1)=⊥)
    (hExact : ∃ (Y : Type u) (g : Group Y), let _ := g; Models T Y ∧ centralLayer Y n≠⊥)
    (internal : Bool) :
    CentralDeletionHostBudget T n a b q internal ↔ ArrayNumber (n+1) a b Bitslot.{u}≤q := by
  refine ⟨deletionClass_arbitrary_binary_lower (hδ₀.trans hδ) hab hBound hExact,?_⟩
  intro h
  have hA := (arrayCover_iff_number (hδ₀.trans hδ) hab _).mpr h
  obtain ⟨R,H,GH,hR,hBoundH,hCov⟩ := deletionClass_internal_binary_upper T hn hδ₀ hδ haδ hab hStable hBound hA
  exact ⟨R,H,GH,hR,fun j=>⟨(hBoundH j).1,fun _=>(hBoundH j).2 rfl⟩,hCov⟩

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.deletionClass_exact_numerical

@[expose] public section
namespace InvariantsUniversality.Deletion.BorelWordTests
open scoped Classical commutatorElement
universe u v
noncomputable section
open Classical

variable {G : Type u} [Group G]

abbrev ConjugateStep (G : Type u) := G×G×Bool
abbrev ConjugateCertificate (G : Type u) := List (ConjugateStep G)

def signed (b : Bool) (x : G) : G := if b then x else x⁻¹

def stepWord (p : ConjugateStep G) : G := p.1 * signed p.2.2 p.2.1 * p.1⁻¹

def wordRead (L : ConjugateCertificate G) : G := (L.map stepWord).prod

def stepReverse (p : ConjugateStep G) : ConjugateStep G := (p.1,p.2.1,!p.2.2)

theorem stepReverse_read (p : ConjugateStep G) : stepWord (stepReverse p)=(stepWord p)⁻¹ := by
  rcases p with ⟨a,b,s⟩
  cases s <;> simp [stepWord,stepReverse,signed,mul_assoc]

theorem wordRead_inv (L : ConjugateCertificate G) :
    wordRead ((L.map stepReverse).reverse)=(wordRead L)⁻¹ := by
  simp only [wordRead,List.map_reverse,List.map_map,List.prod_inv_reverse]
  apply congrArg List.prod
  apply congrArg List.reverse
  apply List.map_congr_left
  intro p _
  exact stepReverse_read p

def CertificateFor (S : Set G) (L : ConjugateCertificate G) : Prop := ∀ p∈L,p.2.1∈S

theorem normalClosure_iff_certificate (S : Set G) (x : G) :
    x∈Subgroup.normalClosure S ↔ ∃ L : ConjugateCertificate G, CertificateFor S L ∧ wordRead L=x := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨z,hz,hC⟩ := Group.mem_conjugatesOfSet_iff.mp hy
      obtain ⟨c,hc⟩ := isConj_iff.mp hC
      exact ⟨[(c,z,true)],fun p hp=>List.mem_singleton.mp hp ▸ hz,by simpa [wordRead,stepWord,signed] using hc⟩
    | one => exact ⟨[],fun p hp=>(List.not_mem_nil hp).elim,rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨L,hL,rfl⟩ := hx
      obtain ⟨M,hM,rfl⟩ := hy
      refine ⟨L++M,?_,by simp only [wordRead,List.map_append,List.prod_append]⟩
      intro p hp
      exact (List.mem_append.mp hp).elim (hL _) (hM _)
    | inv x _ hx =>
      obtain ⟨L,hL,rfl⟩ := hx
      refine ⟨(L.map stepReverse).reverse,?_,wordRead_inv L⟩
      intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp)
      exact hL q hq
  · rintro ⟨L,hL,rfl⟩
    induction L with
    | nil => exact (Subgroup.normalClosure S).one_mem
    | cons p ps ih =>
      have hp : p.2.1∈Subgroup.normalClosure S := Subgroup.subset_normalClosure (hL p (List.mem_cons_self ..))
      have he : signed p.2.2 p.2.1∈Subgroup.normalClosure S := by
        cases h : p.2.2
        · simpa only [signed,h,Bool.false_eq_true,ite_false] using (Subgroup.normalClosure S).inv_mem hp
        · simpa only [signed,h,ite_true] using hp
      have hc := (inferInstance : (Subgroup.normalClosure S).Normal).conj_mem _ he p.1
      exact (Subgroup.normalClosure S).mul_mem hc (ih (fun q hq=>hL q (List.mem_cons_of_mem p hq)))

variable {X : Type v} [MeasurableSpace X]

omit [Group G] in
theorem certificateFor_measurable (S : X→Set G) (hS : ∀ g,MeasurableSet {x | g∈S x})
    (L : ConjugateCertificate G) : MeasurableSet {x | CertificateFor (S x) L} := by
  induction L with
  | nil => simp [CertificateFor]
  | cons p L hL =>
    have he : {x | CertificateFor (S x) (p::L)}={x | p.2.1∈S x}∩{x | CertificateFor (S x) L} := by
      ext x
      simp [CertificateFor,List.mem_cons]
    rw [he]
    exact (hS _).inter hL

theorem normalClosure_measurable [Countable G] (S : X→Set G) (hS : ∀ g,MeasurableSet {x | g∈S x})
    (w : G) : MeasurableSet {x | w∈Subgroup.normalClosure (S x)} := by
  have he : {x | w∈Subgroup.normalClosure (S x)}=
      ⋃ L : {L : ConjugateCertificate G // wordRead L=w}, {x | CertificateFor (S x) L.val} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Subtype.exists]
    rw [normalClosure_iff_certificate]
    apply exists_congr
    intro L
    exact ⟨fun ⟨hL,he⟩=>⟨he,hL⟩,fun ⟨he,hL⟩=>⟨hL,he⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun L=>certificateFor_measurable S hS L.val

def commutatorRows (K : Subgroup G) : Set G := {x | ∃ g k : G,k∈K ∧ ⁅g,k⁆=x}

theorem commutatorRows_measurable [Countable G] (K : X→Subgroup G)
    (hK : ∀ k : G,MeasurableSet {x | k∈K x}) (w : G) :
    MeasurableSet {x | w∈commutatorRows (K x)} := by
  have he : {x | w∈commutatorRows (K x)}=⋃ g : G,⋃ k : {k : G // ⁅g,k⁆=w}, {x | k.val∈K x} := by
    ext x
    simp only [commutatorRows, Set.mem_ofPred_eq,Set.mem_iUnion,Subtype.exists]
    apply exists_congr
    intro g
    apply exists_congr
    intro k
    exact ⟨fun ⟨hk,he⟩=>⟨he,hk⟩,fun ⟨he,hk⟩=>⟨hk,he⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun _=>MeasurableSet.iUnion fun k=>hK k.val

theorem normal_commutator_search_borel [Countable G] (K : X→Subgroup G)
    (hK : ∀ k : G,MeasurableSet {x | k∈K x}) (w : G) :
    MeasurableSet {x | w∈Subgroup.normalClosure (commutatorRows (K x))} :=
  normalClosure_measurable (commutatorRows ∘ K) (commutatorRows_measurable K hK) w

end
end InvariantsUniversality.Deletion.BorelWordTests

#print axioms InvariantsUniversality.Deletion.BorelWordTests.normalClosure_measurable
#print axioms InvariantsUniversality.Deletion.BorelWordTests.normal_commutator_search_borel

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open scoped Classical commutatorElement
open BorelWordTests
universe u
noncomputable section
open Classical

variable {J V : Type u} [LinearOrder J] [CommGroup V] (T : Set Law) {n r : ℕ}
variable (read : ∀ j : Fin (n+1),(Fin (j.val+1)→J)→PayloadPalette T V (n+1))
variable (e : Fin r↪J)

local notation "B" => decodedBank T read
local notation "incl" => relFreeIncluded T e
local notation "ret" => relFreeRetracted T e

def projectedRows : Set (RelativelyFree T (Fin r)) :=
  {z | ∃ U : Finset (Fin r),∃ w v,(w,v)∈completedRows T read (U.map e) ∧ ret w=z}

theorem projectedRows_into_actual : projectedRows T read e⊆ret '' (B).allWords := by
  rintro z ⟨U,w,v,hw,rfl⟩
  exact ⟨w,⟨U.map e,v,hw⟩,rfl⟩

omit [LinearOrder J] in
theorem range_roster_image_exists (S : Finset J) (h : (S : Set J)⊆Set.range e) :
    ∃ U : Finset (Fin r), U.map e=S := by
  refine ⟨S.preimage e e.injective.injOn,?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    exact Finset.mem_preimage.mp hx
  · intro hy
    obtain ⟨x,rfl⟩ := h hy
    exact Finset.mem_map.mpr ⟨x,Finset.mem_preimage.mpr hy,rfl⟩

theorem projectedRows_catches_actual : ret '' (B).allWords⊆insert 1 (projectedRows T read e) := by
  rintro _ ⟨w,⟨S,hw⟩,rfl⟩
  by_cases h : (S : Set J)⊆Set.range e
  · obtain ⟨U,rfl⟩ := range_roster_image_exists e S h
    obtain ⟨v,hv⟩ := hw
    exact Set.mem_insert_of_mem _ ⟨U,w,v,hv,rfl⟩
  · obtain ⟨j,hj,hn⟩ : ∃ j∈S,j∉Set.range e := by simpa [Set.not_subset] using h
    have he := BrunnianBank.offGuest_support_retract_eq_one ret S w ((B).actual S w hw) j hj
      (relFreeRetraction_off_image T e j hn)
    rw [he]
    exact Set.mem_insert _ _

theorem normalClosure_projected_exact :
    Subgroup.normalClosure (projectedRows T read e)=(B).normalKernel.map ret := by
  have hSurj : Function.Surjective ret := (relFreeRetraction_left_inverse T e).surjective
  change _=(Subgroup.normalClosure (B).allWords).map ret
  rw [Subgroup.map_normalClosure _ _ hSurj]
  apply le_antisymm
  · exact Subgroup.normalClosure_le_normal (fun x hx=>Subgroup.subset_normalClosure (projectedRows_into_actual T read e hx))
  · apply Subgroup.normalClosure_le_normal
    intro x hx
    rcases Set.mem_insert_iff.mp (projectedRows_catches_actual T read e hx) with h|h
    · rw [h]
      exact (Subgroup.normalClosure _).one_mem
    · exact Subgroup.subset_normalClosure h

theorem included_mem_actualKernel_iff (w : RelativelyFree T (Fin r)) :
    incl w∈(B).normalKernel ↔ w∈Subgroup.normalClosure (projectedRows T read e) := by
  rw [normalClosure_projected_exact]
  constructor
  · intro hw
    exact ⟨incl w,hw,relFreeRetraction_left_inverse T e w⟩
  · rintro ⟨z,hz,rfl⟩
    have he := relFree_comp_retract_is_restrict T e (imageSupport e) (imageSupport_range e)
    change ((incl).comp ret) z∈(B).normalKernel
    rw [he]
    exact (B).normalKernel_deletionInvariant (imageSupport e) z hz

instance projectedKernel_normal :
    (Subgroup.normalClosure (projectedRows T read e)).Normal := inferInstance

theorem local_kernelCommutator_exact :
    ((kernelCommutator (B).normalKernel).map ret)=
      kernelCommutator (Subgroup.normalClosure (projectedRows T read e)) := by
  unfold kernelCommutator
  rw [Subgroup.map_commutator,←normalClosure_projected_exact T read e]
  congr 1
  exact Subgroup.map_top_of_surjective _ (relFreeRetraction_left_inverse T e).surjective

theorem included_mem_actualCommutator_iff (w : RelativelyFree T (Fin r)) :
    incl w∈kernelCommutator (B).normalKernel ↔
      w∈kernelCommutator (Subgroup.normalClosure (projectedRows T read e)) := by
  rw [←local_kernelCommutator_exact T read e]
  constructor
  · intro h
    exact ⟨incl w,h,relFreeRetraction_left_inverse T e w⟩
  · rintro ⟨z,hz,rfl⟩
    have he := relFree_comp_retract_is_restrict T e (imageSupport e) (imageSupport_range e)
    change ((incl).comp ret) z∈kernelCommutator (B).normalKernel
    rw [he]
    exact kernelComm_preserved ((freeDeletable T J).restrict (imageSupport e))
      (by
        rintro _ ⟨y,hy,rfl⟩
        exact (B).normalKernel_deletionInvariant (imageSupport e) y hy)
      ⟨z,hz,rfl⟩

theorem kernelCommutator_eq_normal_search {G : Type u} [Group G] (K : Subgroup G) [K.Normal] :
    kernelCommutator K=Subgroup.normalClosure (commutatorRows K) := by
  apply le_antisymm
  · rw [kernelCommutator,Subgroup.commutator_le]
    exact fun g _ k hk=>Subgroup.subset_normalClosure ⟨g,k,hk,rfl⟩
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨g,k,hk,rfl⟩
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) hk

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.included_mem_actualKernel_iff
#print axioms InvariantsUniversality.Deletion.EquationalGroups.included_mem_actualCommutator_iff

@[expose] public section
namespace InvariantsUniversality.Deletion.CocycleRealization
open InvariantsUniversality.BorelTensors
open scoped CentralPushout
open CentralPushout
universe u v w
noncomputable section

variable {Q : Type u} {V : Type v} {B : Type w} [Group Q] [CommGroup V] [Group B]

structure Cocycle (Q : Type u) (V : Type v) [Group Q] [CommGroup V] where
  cost : Q→Q→V
  one_left : ∀ x,cost 1 x=1
  one_right : ∀ x,cost x 1=1
  equation : ∀ x y z,cost x y*cost (x*y) z=cost y z*cost x (y*z)

namespace Cocycle
variable (C : Cocycle Q V)

theorem symm_inv (q : Q) : C.cost q⁻¹ q=C.cost q q⁻¹ := by
  have h := C.equation q⁻¹ q q⁻¹
  simpa only [inv_mul_cancel,mul_inv_cancel,C.one_left,C.one_right,mul_one] using h

@[instance_reducible] def twistedGroup : Group (Q×V) where
  one := (1,1)
  mul x y := (x.1*y.1,x.2*y.2*C.cost x.1 y.1)
  inv x := (x.1⁻¹,(x.2*C.cost x.1 x.1⁻¹)⁻¹)
  npow := @npowRec (Q×V) ⟨(1,1)⟩ ⟨fun x y=>(x.1*y.1,x.2*y.2*C.cost x.1 y.1)⟩
  zpow := @zpowRec (Q×V) ⟨(1,1)⟩ ⟨fun x y=>(x.1*y.1,x.2*y.2*C.cost x.1 y.1)⟩
    ⟨fun x=>(x.1⁻¹,(x.2*C.cost x.1 x.1⁻¹)⁻¹)⟩
    (@npowRec (Q×V) ⟨(1,1)⟩ ⟨fun x y=>(x.1*y.1,x.2*y.2*C.cost x.1 y.1)⟩)
  div x y := (x.1*y.1⁻¹,x.2*(y.2*C.cost y.1 y.1⁻¹)⁻¹*C.cost x.1 y.1⁻¹)
  one_mul x := by
    apply Prod.ext
    · exact one_mul _
    · change 1*x.2*C.cost 1 x.1=x.2
      rw [C.one_left,one_mul,mul_one]
  mul_one x := by
    apply Prod.ext
    · exact mul_one _
    · change x.2*1*C.cost x.1 1=x.2
      rw [C.one_right,mul_one,mul_one]
  mul_assoc x y z := by
    apply Prod.ext
    · exact mul_assoc _ _ _
    · change x.2*y.2*C.cost x.1 y.1*z.2*C.cost (x.1*y.1) z.1=
        x.2*(y.2*z.2*C.cost y.1 z.1)*C.cost x.1 (y.1*z.1)
      calc
        _= (x.2*y.2*z.2)*(C.cost x.1 y.1*C.cost (x.1*y.1) z.1) := by ac_rfl
        _= (x.2*y.2*z.2)*(C.cost y.1 z.1*C.cost x.1 (y.1*z.1)) := by rw [C.equation]
        _= _ := by ac_rfl
  inv_mul_cancel x := by
    apply Prod.ext
    · exact inv_mul_cancel _
    · change (x.2*C.cost x.1 x.1⁻¹)⁻¹*x.2*C.cost x.1⁻¹ x.1=1
      rw [C.symm_inv, mul_assoc, inv_mul_cancel]

def TwistedType (_ : Cocycle Q V) := Q×V

instance : Group C.TwistedType := C.twistedGroup

def view (x : C.TwistedType) : Q×V := x
def mkTwisted (x : Q×V) : C.TwistedType := x

theorem ext_view {x y : C.TwistedType} (h : C.view x=C.view y) : x=y := h

end Cocycle

variable (f : B→*Q) (s : Q→B) (hs : Function.RightInverse s f) (h1 : s 1=1)
variable [Fact (f.ker≤Subgroup.center B)]
variable (η : f.ker→*V)

def errorWord (x y : Q) : B := s x*s y*(s (x*y))⁻¹

omit [Fact (f.ker≤Subgroup.center B)] in
include hs in
theorem errorWord_mem (x y : Q) : errorWord s x y∈f.ker := by
  change f (s x*s y*(s (x*y))⁻¹)=1
  rw [map_mul,map_mul,map_inv,hs,hs,hs,mul_inv_cancel]

def errorElt (x y : Q) : f.ker :=
  ⟨errorWord s x y,errorWord_mem f s hs x y⟩

theorem errorElt_cocycle (x y z : Q) :
    errorElt f s hs x y * errorElt f s hs (x*y) z =
      errorElt f s hs y z * errorElt f s hs x (y*z) := by
  apply Subtype.ext
  have hC : errorWord s y z ∈ Subgroup.center B :=
    (Fact.out : f.ker≤Subgroup.center B) (errorWord_mem f s hs y z)
  have he : s x*errorWord s y z=errorWord s y z*s x := Subgroup.mem_center_iff.mp hC _
  change errorWord s x y*errorWord s (x*y) z=errorWord s y z*errorWord s x (y*z)
  calc
    _= (s x*s y)*(s z*(s ((x*y)*z))⁻¹) := by unfold errorWord; group
    _= (s x*errorWord s y z)*(s (y*z)*(s (x*(y*z)))⁻¹) := by rw [mul_assoc x y z]; unfold errorWord; group
    _= (errorWord s y z*s x)*(s (y*z)*(s (x*(y*z)))⁻¹) := by rw [he]
    _= _ := by unfold errorWord; group

def extensionCocycle : Cocycle Q V where
  cost x y := η (errorElt f s hs x y)
  one_left x := by
    have e : errorElt f s hs 1 x=1 := Subtype.ext (by
      change s 1*s x*(s (1*x))⁻¹=1
      rw [h1,one_mul,one_mul,mul_inv_cancel])
    rw [e,map_one]
  one_right x := by
    have e : errorElt f s hs x 1=1 := Subtype.ext (by
      change s x*s 1*(s (x*1))⁻¹=1
      rw [h1,mul_one,mul_one,mul_inv_cancel])
    rw [e,map_one]
  equation x y z := by
    rw [←map_mul,←map_mul,errorElt_cocycle f s hs x y z]

theorem BorelOps_for_cocycle [MeasurableSpace Q] [MeasurableSpace V]
    (hQmul : Measurable (fun p : Q×Q=>p.1*p.2)) (hQinv : Measurable (fun q : Q=>q⁻¹))
    (mVmul : Measurable (fun p : V×V=>p.1*p.2)) (mVinv : Measurable (fun v : V=>v⁻¹))
    (C : Cocycle Q V) (hC : Measurable (Function.uncurry C.cost)) :
    (Measurable fun p : (Q×V)×(Q×V)=>
      (p.1.1*p.2.1,p.1.2*p.2.2*C.cost p.1.1 p.2.1)) ∧
    (Measurable fun p : Q×V=>
      (p.1⁻¹,(p.2*C.cost p.1 p.1⁻¹)⁻¹)) := by
  constructor
  · have mq : Measurable (fun p : (Q×V)×(Q×V)=>p.1.1*p.2.1) :=
      hQmul.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
    have mv : Measurable (fun p : (Q×V)×(Q×V)=>p.1.2*p.2.2) :=
      mVmul.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
    have mh : Measurable (fun p : (Q×V)×(Q×V)=>C.cost p.1.1 p.2.1) :=
      hC.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
    exact mq.prodMk (mVmul.comp (mv.prodMk mh))
  · have mq : Measurable (fun p : Q×V=>p.1⁻¹) := hQinv.comp measurable_fst
    have mh : Measurable (fun p : Q×V=>C.cost p.1 p.1⁻¹) :=
      hC.comp (measurable_fst.prodMk mq)
    exact mq.prodMk (mVinv.comp (mVmul.comp (measurable_snd.prodMk mh)))

end
end InvariantsUniversality.Deletion.CocycleRealization

#print axioms InvariantsUniversality.Deletion.CocycleRealization.extensionCocycle
#print axioms InvariantsUniversality.Deletion.CocycleRealization.BorelOps_for_cocycle

@[expose] public section
namespace InvariantsUniversality.Deletion.CocycleRealization
open CentralPushout
open scoped CentralPushout
universe u v w
noncomputable section

variable {Q : Type u} {V : Type v} {B : Type w} [Group Q] [CommGroup V] [Group B]
variable (f : B→*Q) (s : Q→B) (hs : Function.RightInverse s f) (h1 : s 1=1)
variable [Fact (f.ker≤Subgroup.center B)] (η : f.ker→*V)

local notation "C₀" => extensionCocycle f s hs h1 η
local notation "jB" => insertBase f.ker η
local notation "jV" => insertCentral f.ker η

theorem central_insert_commutes (p : Pushout f.ker η) (v : V) : p * jV v=jV v*p := by
  have h := insertCentral_range_le_center f.ker η (show jV v∈(jV).range from ⟨v,rfl⟩)
  exact Subgroup.mem_center_iff.mp h p

theorem sectionProduct_in_pushout (x y : Q) :
    jB (s x)*jB (s y)=jB (s (x*y))*jV ((C₀).cost x y) := by
  calc
    _ = jB (s x*s y) := (map_mul _ _ _).symm
    _ = jB (errorWord s x y * s (x*y)) := congrArg jB (by unfold errorWord; group)
    _ = jB (errorWord s x y)*jB (s (x*y)) := map_mul _ _ _
    _ = jV ((C₀).cost x y)*jB (s (x*y)) := by
      rw [show jB (errorWord s x y)=jV ((C₀).cost x y) from
        insertBase_agrees_on_A f.ker η (errorElt f s hs x y)]
    _ = _ := (central_insert_commutes f η _ _).symm

def twistedIntoPushout : (C₀).TwistedType→*Pushout f.ker η :=
  { toFun := fun x=>jB (s ((C₀).view x).1)*jV ((C₀).view x).2
    map_one' := by change jB (s 1)*jV 1=1; rw [h1,map_one,map_one,mul_one]
    map_mul' := by
      intro a b
      let x := (C₀).view a
      let y := (C₀).view b
      change jB (s (x.1*y.1))*jV (x.2*y.2*(C₀).cost x.1 y.1)=
        (jB (s x.1)*jV x.2)*(jB (s y.1)*jV y.2)
      symm
      calc
        _ = (jB (s x.1)*jB (s y.1))*(jV x.2*jV y.2) := by
          rw [mul_assoc,←mul_assoc (jV x.2),←central_insert_commutes f η (jB (s y.1)) x.2]
          group
        _ = jB (s (x.1*y.1)) * (jV ((C₀).cost x.1 y.1)*(jV x.2*jV y.2)) := by
          rw [sectionProduct_in_pushout f s hs h1 η,mul_assoc]
        _ = _ := by rw [←map_mul,←map_mul,mul_comm ((C₀).cost x.1 y.1)] }

def pushoutToLower : Pushout f.ker η→*Q :=
  (QuotientGroup.quotientKerEquivOfSurjective f hs.surjective).toMonoidHom.comp (lowerRead f.ker η)

theorem pushoutToLower_base (x : B) : pushoutToLower f s hs η (jB x)=f x := rfl

theorem pushoutToLower_central (v : V) : pushoutToLower f s hs η (jV v)=1 := by
  change f 1=1
  rw [map_one]

theorem twistedIntoPushout_injective : Function.Injective (twistedIntoPushout f s hs h1 η) := by
  intro a b h
  let x := (C₀).view a
  let y := (C₀).view b
  change jB (s x.1)*jV x.2=jB (s y.1)*jV y.2 at h
  have he := congrArg (pushoutToLower f s hs η) h
  rw [map_mul,map_mul,pushoutToLower_base,pushoutToLower_base,pushoutToLower_central,pushoutToLower_central,
    mul_one,mul_one,hs,hs] at he
  have hv : jV x.2=jV y.2 := by rw [he] at h; exact mul_left_cancel h
  exact (C₀).ext_view (Prod.ext he (insertCentral_injective f.ker η hv))

theorem twistedIntoPushout_surjective : Function.Surjective (twistedIntoPushout f s hs h1 η) := by
  intro p
  obtain ⟨⟨b,v⟩,rfl⟩ := QuotientGroup.mk'_surjective (centralGraph f.ker η) p
  let a : f.ker := ⟨(s (f b))⁻¹*b,by
    change f ((s (f b))⁻¹*b)=1
    rw [map_mul,map_inv,hs,inv_mul_cancel]⟩
  refine ⟨(C₀).mkTwisted (f b,η a*v),?_⟩
  change jB (s (f b))*jV (η a*v)=mk f.ker η (b,v)
  rw [map_mul,←insertBase_agrees_on_A f.ker η a,←mul_assoc,←map_mul]
  have hb : s (f b)*a.val=b := by
    change s (f b)*((s (f b))⁻¹*b)=b
    group
  rw [hb]
  change mk f.ker η (b,1)*mk f.ker η (1,v)=_
  rw [←map_mul]
  change mk f.ker η (b*1,1*v)=_
  rw [mul_one,one_mul]

def twistedPushoutIso : (C₀).TwistedType ≃* Pushout f.ker η :=
  MulEquiv.ofBijective (twistedIntoPushout f s hs h1 η)
    ⟨twistedIntoPushout_injective f s hs h1 η,twistedIntoPushout_surjective f s hs h1 η⟩

end
end InvariantsUniversality.Deletion.CocycleRealization

#print axioms InvariantsUniversality.Deletion.CocycleRealization.twistedPushoutIso

@[expose] public section
namespace InvariantsUniversality.Deletion.BorelWordTests
open scoped Classical
universe u v
noncomputable section
open Classical

variable {X : Type u}

def leastHit (P : X→ℕ→Prop) (x : X) : ℕ :=
  if h : ∃ n,P x n then Nat.find h else 0

theorem leastHit_mem (P : X→ℕ→Prop) (x : X) (h : ∃ n,P x n) : P x (leastHit P x) := by
  rw [leastHit,dite_eq_left h]
  exact Nat.find_spec h

theorem leastHit_iff (P : X→ℕ→Prop) (x : X) (n : ℕ) :
    leastHit P x=n ↔ (P x n ∧ ∀ m<n,¬P x m) ∨ ((¬∃ k,P x k) ∧ n=0) := by
  by_cases h : ∃ k,P x k
  · rw [leastHit,dite_eq_left h]
    have he (e : Nat.find h=n) : P x n ∧ ∀ m<n,¬P x m := by
      subst n
      exact ⟨Nat.find_spec h,fun _ hm=>Nat.find_min h hm⟩
    exact ⟨fun e=>Or.inl (he e),fun e=>e.elim (fun hA=>(Nat.find_eq_iff h).2 hA) (fun hB=>(hB.1 h).elim)⟩
  · rw [leastHit,dite_eq_right h]
    exact ⟨fun hn=>Or.inr ⟨h,hn.symm⟩,fun e=> e.elim (fun he=>(h ⟨n,he.1⟩).elim) (fun he=>he.2.symm)⟩

variable [MeasurableSpace X]

theorem leastHit_measurable (P : X→ℕ→Prop) (hP : ∀ n, MeasurableSet {x | P x n}) :
    Measurable (leastHit P) := by
  intro S _
  have hf (n : ℕ) : MeasurableSet {x | leastHit P x=n} := by
    have he : {x | leastHit P x=n}=
      ({x | P x n}∩⋂ m : Fin n, {x | P x m.val}ᶜ) ∪
      ((⋃ k : ℕ,{x | P x k})ᶜ∩({x : X | n=0} : Set X)) := by
      ext x
      simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_iInter,Set.mem_inter_iff,Set.mem_union,
        Set.mem_compl_iff]
      rw [leastHit_iff]
      exact ⟨fun H=>H.elim (fun ⟨h₁,h₂⟩=>Or.inl ⟨h₁,fun i=>h₂ i.val i.isLt⟩) Or.inr,
        fun H=>H.elim (fun ⟨h₁,h₂⟩=>Or.inl ⟨h₁,fun i hi=>h₂ ⟨i,hi⟩⟩) Or.inr⟩
    rw [he]
    exact ((hP n).inter (MeasurableSet.iInter fun m=>(hP (m : Fin n).val).compl)).union
      ((MeasurableSet.iUnion hP).compl.inter (by
        by_cases h : n=0
        · simp [h]
        · simp [h]))
  have he : leastHit P ⁻¹' S=⋃ n : S, {x | leastHit P x=n.val} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Subtype.exists]
    exact ⟨fun h=>⟨_,h,rfl⟩,fun ⟨n,hn,h⟩=>h.symm ▸ hn⟩
  rw [he]
  exact MeasurableSet.iUnion fun n=>hf n.val

theorem measurable_by_countable_fibres {Y : Type v} [MeasurableSpace Y] [Countable Y] {f : X→Y}
    (h : ∀ y,MeasurableSet {x | f x=y}) : Measurable f := by
  intro S _
  have he : f ⁻¹' S=⋃ y : S, {x | f x=y.val} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Subtype.exists]
    exact ⟨fun h=>⟨_,h,rfl⟩,fun ⟨n,hn,h⟩=>h.symm ▸ hn⟩
  rw [he]
  exact MeasurableSet.iUnion fun y=>h y.val

theorem measurable_evaluate_countable {Y : Type v} [MeasurableSpace Y]
    {C : Type*} [Countable C] {f : X→Y} (i : X→C) [MeasurableSpace C] [MeasurableSingletonClass C]
    (hi : Measurable i) (F : C→X→Y) (hF : ∀ c,Measurable (F c)) (hf : ∀ x,f x=F (i x) x) :
    Measurable f := by
  intro S hS
  have he : f ⁻¹' S=⋃ c : C, {x | i x=c}∩(F c ⁻¹' S) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq,hf]
    exact ⟨fun h=>⟨i x,rfl,h⟩,fun ⟨_,hi,h⟩=>hi.symm ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun c=>(hi (measurableSet_singleton c)).inter (hF c hS)

end
end InvariantsUniversality.Deletion.BorelWordTests

#print axioms InvariantsUniversality.Deletion.BorelWordTests.leastHit_measurable

@[expose] public section
namespace InvariantsUniversality.Deletion.BorelWordTests
open scoped Classical
universe u
noncomputable section
open Classical

abbrev TupleShape (n : ℕ) := Σ r : ℕ, (Fin r→Fin n)×(Fin n→Fin r)

def TupleShape.Valid {X : Type u} [LinearOrder X] {n : ℕ} (p : TupleShape n) (x : Fin n→X) : Prop :=
  StrictMono (x ∘ p.2.1) ∧ ∀ i,x (p.2.1 (p.2.2 i))=x i

theorem tupleShape_exists {X : Type u} [LinearOrder X] {n : ℕ} (x : Fin n→X) :
    ∃ p : TupleShape n,p.Valid x := by
  let S : Finset X := Finset.univ.image x
  let z : Fin S.card↪o X := S.orderEmbOfFin rfl
  have hz (j : Fin S.card) : ∃ i : Fin n,x i=z j := by
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S rfl j)
    exact ⟨i,he⟩
  let parent (j : Fin S.card) := Classical.choose (hz j)
  have hp (j : Fin S.card) : x (parent j)=z j := Classical.choose_spec (hz j)
  have hPos (i : Fin n) : ∃ j : Fin S.card,z j=x i := by
    have h : x i∈Set.range z := by
      rw [show Set.range z=(S : Set X) from Finset.range_orderEmbOfFin S rfl]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    exact h
  let pos (i : Fin n) := Classical.choose (hPos i)
  refine ⟨⟨S.card,parent,pos⟩,?_,?_⟩
  · intro a b h
    change x (parent a)<x (parent b)
    rw [hp,hp]
    exact z.strictMono h
  · intro i
    change x (parent (pos i))=x i
    rw [hp]
    exact Classical.choose_spec (hPos i)

theorem tupleShape_range {X : Type u} [LinearOrder X] {n : ℕ} (p : TupleShape n) (x : Fin n→X)
    (h : p.Valid x) :
    Set.range (x ∘ p.2.1)=Set.range x := by
  ext y
  exact ⟨fun ⟨j,hj⟩=>⟨p.2.1 j,hj⟩,fun ⟨i,hi⟩=>⟨p.2.2 i,(h.2 i).trans hi⟩⟩

variable {X : Type u} [LinearOrder X] [MeasurableSpace X] [MeasurableEq X]

theorem tupleShape_valid_measurable (hOrder : MeasurableSet {z : X×X | z.1<z.2})
    {n : ℕ} (p : TupleShape n) : MeasurableSet {x : Fin n→X | p.Valid x} := by
  have hA (a b : Fin p.1) : MeasurableSet {x : Fin n→X | a<b → x (p.2.1 a)<x (p.2.1 b)} := by
    by_cases hab : a<b
    · have hm : Measurable (fun x : Fin n→X =>(x (p.2.1 a),x (p.2.1 b))) :=
        (measurable_pi_apply _).prodMk (measurable_pi_apply _)
      have hf : MeasurableSet {x : Fin n→X | x (p.2.1 a)<x (p.2.1 b)} := hm hOrder
      simpa only [hab,true_implies] using hf
    · simp [hab]
  have hB (i : Fin n) : MeasurableSet {x : Fin n→X | x (p.2.1 (p.2.2 i))=x i} :=
    measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)
  have he : {x : Fin n→X | p.Valid x}=
      (⋂ a : Fin p.1,⋂ b : Fin p.1,{x : Fin n→X | a<b → x (p.2.1 a)<x (p.2.1 b)}) ∩
      ⋂ i : Fin n, {x : Fin n→X | x (p.2.1 (p.2.2 i))=x i} := by
    ext x
    simp [TupleShape.Valid,StrictMono]
  rw [he]
  exact (MeasurableSet.iInter fun a=>MeasurableSet.iInter fun b=>hA a b).inter
    (MeasurableSet.iInter hB)

def enumerateTupleShape (n : ℕ) : ℕ→TupleShape n :=
  let _ : Nonempty (TupleShape n) := ⟨⟨n,id,id⟩⟩
  (exists_surjective_nat (TupleShape n)).choose

theorem enumerateTupleShape_onto (n : ℕ) : Function.Surjective (enumerateTupleShape n) :=
  let _ : Nonempty (TupleShape n) := ⟨⟨n,id,id⟩⟩
  (exists_surjective_nat (TupleShape n)).choose_spec

def tupleShapeIndex {n : ℕ} (x : Fin n→X) : ℕ :=
  leastHit (fun x k=>(enumerateTupleShape n k).Valid x) x

omit [MeasurableSpace X] [MeasurableEq X] in
theorem tupleShapeIndex_valid {n : ℕ} (x : Fin n→X) :
    (enumerateTupleShape n (tupleShapeIndex x)).Valid x := by
  obtain ⟨p,hp⟩ := tupleShape_exists x
  obtain ⟨i,rfl⟩ := enumerateTupleShape_onto n p
  have h : ∃ k,(enumerateTupleShape n k).Valid x := ⟨i,hp⟩
  exact leastHit_mem (fun x k=>(enumerateTupleShape n k).Valid x) x h

theorem tupleShapeIndex_measurable (hOrder : MeasurableSet {z : X×X | z.1<z.2}) (n : ℕ) :
    Measurable (tupleShapeIndex (X:=X) (n:=n)) :=
  leastHit_measurable _ (fun k=>tupleShape_valid_measurable hOrder (enumerateTupleShape n k))

end
end InvariantsUniversality.Deletion.BorelWordTests

#print axioms InvariantsUniversality.Deletion.BorelWordTests.tupleShapeIndex_valid
#print axioms InvariantsUniversality.Deletion.BorelWordTests.tupleShapeIndex_measurable

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open scoped Classical
noncomputable section
open Classical

variable {I J V : Type} [LinearOrder I] [LinearOrder J] [CommGroup V] (T : Set Law) {n : ℕ}
variable (e : I↪o J)
variable (read : ∀ k : Fin (n+1),(Fin (k.val+1)→J)→PayloadPalette T V (n+1))

def pullbackRows : ∀ k : Fin (n+1),(Fin (k.val+1)→I)→PayloadPalette T V (n+1) :=
  fun k x=>read k (fun i=>e (x i))

theorem included_brunnian_iff (S : Finset I) (x : RelativelyFree T I) :
    relFreeIncluded T e.toEmbedding x∈ (freeDeletable T J).finiteCuts.brunnian (S.map e.toEmbedding) ↔
      x∈(freeDeletable T I).finiteCuts.brunnian S := by
  refine ⟨?_,included_brunnian T e.toEmbedding S x⟩
  intro h
  let f := relFreeIncluded T e.toEmbedding
  have hi := (relFreeRetraction_left_inverse T e.toEmbedding).injective
  obtain ⟨hR,hD⟩ := ((freeDeletable T J).brunnian_iff_actual_single_deletions _ _).mp h
  rw [(freeDeletable T I).brunnian_iff_actual_single_deletions]
  refine ⟨hi ?_,fun i hiS=>hi ?_⟩
  · have hC := congrArg (fun f : RelativelyFree T I→*RelativelyFree T J=>f x)
      (included_restrict T e.toEmbedding S)
    exact hC.trans hR
  · have hC := congrArg (fun f : RelativelyFree T I→*RelativelyFree T J=>f x)
      (included_drop T e.toEmbedding i)
    exact hC.trans ((hD (e i) (Finset.mem_map.mpr ⟨i,hiS,rfl⟩)).trans (map_one f).symm)

omit [CommGroup V] in
theorem decodedRows_pullback (S : Finset I) (hS : 0<S.card ∧ S.card≤n+1)
    (hE : 0<(S.map e.toEmbedding).card ∧ (S.map e.toEmbedding).card≤n+1) :
    decodedRows T read (S.map e.toEmbedding) hE=
      (decodedRows T (pullbackRows T e read) S hS).map (rowImage T e) := by
  let r := supportArity S hS
  have he : supportArity (S.map e.toEmbedding) hE=r := sortedSupport_under e S hS
  have hCard : (S.map e.toEmbedding).card=r.val+1 := by rw [←he]; exact supportArity_card _ hE
  have hSorted : (S.map e.toEmbedding).orderEmbOfFin hCard=(sortedSupport S hS).trans e :=
    sorted_support_map e S (supportArity_card S hS)
  rw [decodedRows_eq_arity T read _ hE r he,hSorted]
  rw [decodedRows_eq_arity T (pullbackRows T e read) S hS r rfl]
  let s := sortedSupport S hS
  let L := read r ((s.trans e).toEmbedding) r
  let g : RelativelyFree T (Fin (r.val+1))×V→RelativelyFree T I×V :=
    fun z=>(relFreeIncluded T s.toEmbedding z.1,z.2)
  let h : RelativelyFree T (Fin (r.val+1))×V→RelativelyFree T J×V :=
    fun z=>(relFreeIncluded T (s.trans e).toEmbedding z.1,z.2)
  let p : RelativelyFree T I×V→Bool := fun z=>decide (z.1∈(freeDeletable T I).finiteCuts.brunnian S)
  let q : RelativelyFree T J×V→Bool := fun z=>decide (z.1∈(freeDeletable T J).finiteCuts.brunnian (S.map e.toEmbedding))
  change (L.map h).filter q=((L.map g).filter p).map (rowImage T e)
  have hg : h=rowImage T e ∘ g := by
    funext z
    change (relFreeIncluded T (s.trans e).toEmbedding z.1,z.2)=
      (relFreeIncluded T e.toEmbedding (relFreeIncluded T s.toEmbedding z.1),z.2)
    refine Prod.ext ?_ rfl
    exact (congrArg (fun f : RelativelyFree T (Fin (r.val+1))→*RelativelyFree T J=>f z.1)
      (included_comp T s.toEmbedding e.toEmbedding)).symm
  have hp : q ∘ rowImage T e=p := by
    funext z
    exact (decide_eq_decide).2 (included_brunnian_iff T e S z.1)
  rw [hg,←List.map_map, List.filter_map,hp]

omit [CommGroup V] in
theorem rowImage_injective : Function.Injective (rowImage (V:=V) T e) := by
  intro a b h
  exact Prod.ext ((relFreeRetraction_left_inverse T e.toEmbedding).injective (congrArg Prod.fst h))
    (congrArg (fun z : RelativelyFree T J×V => z.2) h)

theorem completedRows_pullback (S : Finset I) (z : RelativelyFree T J×V) :
    z∈completedRows T read (S.map e.toEmbedding) ↔
      ∃ y∈completedRows T (pullbackRows T e read) S,rowImage T e y=z := by
  by_cases hS : 0<S.card ∧ S.card≤n+1
  · have hE : 0<(S.map e.toEmbedding).card ∧ (S.map e.toEmbedding).card≤n+1 := by simpa using hS
    let L := decodedRows T (pullbackRows T e read) S hS
    have hR := decodedRows_pullback T e read S hS hE
    rw [completedRows,dite_eq_left hE,completedRows,dite_eq_left hS,hR]
    dsimp only
    have hf (x : RelativelyFree T I) :
        relFreeIncluded T e.toEmbedding x∉(L.map (rowImage T e)).map Prod.fst ↔
          x∉L.map Prod.fst := by
      apply not_congr
      constructor
      · intro h
        obtain ⟨v,hv,he⟩ := List.mem_map.mp h
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
        exact List.mem_map.mpr ⟨w,hw,(relFreeRetraction_left_inverse T e.toEmbedding).injective he⟩
      · intro h
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
        exact List.mem_map.mpr ⟨rowImage T e w,List.mem_map.mpr ⟨w,hw,rfl⟩,rfl⟩
    constructor
    · intro hz
      rcases List.mem_append.mp hz with hz|hz
      · obtain ⟨v,hv,he⟩ := List.mem_map.mp hz
        exact ⟨v,List.mem_append_left _ hv,he⟩
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
        obtain ⟨hw,hn⟩ := List.mem_filter.mp hw
        obtain ⟨x,hx,rfl⟩ := (included_mandatoryWords T e.toEmbedding n S w).mp (Finset.mem_toList.mp hw)
        refine ⟨(x,1),List.mem_append_right _ (List.mem_map.mpr ⟨x,?_,rfl⟩),rfl⟩
        exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr hx,decide_eq_true ((hf x).mp (of_decide_eq_true hn))⟩
    · rintro ⟨v,hv,rfl⟩
      rcases List.mem_append.mp hv with hv|hv
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        obtain ⟨hx,hn⟩ := List.mem_filter.mp hx
        refine List.mem_append_right _ (List.mem_map.mpr ⟨relFreeIncluded T e.toEmbedding x,?_,rfl⟩)
        exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr ((included_mandatoryWords T e.toEmbedding n S _).mpr
          ⟨x,Finset.mem_toList.mp hx,rfl⟩),decide_eq_true ((hf x).mpr (of_decide_eq_true hn))⟩
  · have hE : ¬(0<(S.map e.toEmbedding).card ∧ (S.map e.toEmbedding).card≤n+1) := by simpa using hS
    rw [completedRows,dite_eq_right hE,completedRows,dite_eq_right hS]
    simp

theorem projectedRows_pullback {r : ℕ} (x : Fin r↪o J) :
    projectedRows T read x.toEmbedding=(decodedBank T (pullbackRows T x read)).allWords := by
  ext z
  constructor
  · rintro ⟨U,w,v,hw,he⟩
    obtain ⟨y,hy,hy'⟩ := (completedRows_pullback T x read U (w,v)).mp hw
    have hz : y.1=z := by
      rw [←he,←show relFreeIncluded T x.toEmbedding y.1=w from congrArg Prod.fst hy',
        relFreeRetraction_left_inverse]
    exact ⟨U,y.2,hz ▸ hy⟩
  · rintro ⟨U,v,hv⟩
    refine ⟨U,relFreeIncluded T x.toEmbedding z,v,?_,relFreeRetraction_left_inverse T x.toEmbedding z⟩
    exact (completedRows_pullback T x read U _).mpr ⟨(z,v),hv,rfl⟩

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.projectedRows_pullback

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open scoped Classical
open BorelWordTests
noncomputable section
open Classical

variable {J V : Type} [LinearOrder J] [MeasurableSpace J] [CommGroup V] (T : Set Law) {n : ℕ}
variable (read : ∀ k : Fin (n+1),(Fin (k.val+1)→J)→PayloadPalette T V (n+1))

/-- The length/word-coordinate tests of a measurable finite payload decoder. -/
structure BorelRowWords : Prop where
  index : ∀ k : Fin (n+1),∀ j : ℕ,MeasurableSet {x : Fin (k.val+1)→J | j<((read k x) k).length}
  word : ∀ k : Fin (n+1),∀ j : ℕ,∀ w : RelativelyFree T (Fin (k.val+1)),
    MeasurableSet {x : Fin (k.val+1)→J | (((read k x) k).getD j (1,1)).1=w}

def localReadFor {r : ℕ} (x : Fin r→J) : ∀ k : Fin (n+1),(Fin (k.val+1)→Fin r)→PayloadPalette T V (n+1) :=
  fun k p=>read k (x ∘ p)

theorem completedRows_words_iff {I : Type} [LinearOrder I] {W : Type} [CommGroup W]
    (a : ∀ k : Fin (n+1),(Fin (k.val+1)→I)→PayloadPalette T W (n+1))
    (S : Finset I) (hS : 0<S.card ∧ S.card≤n+1) (w : RelativelyFree T I) :
    (∃ v,(w,v)∈completedRows T a S) ↔
      (∃ z∈(a (supportArity S hS) (sortedSupport S hS) (supportArity S hS)),
        relFreeIncluded T (sortedSupport S hS).toEmbedding z.1=w ∧
          w∈(freeDeletable T I).finiteCuts.brunnian S) ∨
      w∈(freeDeletable T I).mandatoryWords n S := by
  constructor
  · rintro ⟨v,hv⟩
    rw [completedRows,dite_eq_left hS] at hv
    rcases List.mem_append.mp hv with hv|hv
    · have hbr := of_decide_eq_true (List.mem_filter.mp hv).2
      obtain ⟨z,hz,he⟩ := List.mem_map.mp (List.mem_filter.mp hv).1
      exact Or.inl ⟨z,hz,congrArg Prod.fst he,hbr⟩
    · obtain ⟨z,hz,he⟩ := List.mem_map.mp hv
      have hw : z=w := congrArg Prod.fst he
      rw [←hw]
      exact Or.inr (Finset.mem_toList.mp ((List.mem_filter.mp hz).1))
  · rintro (⟨z,hz,hEq,hBr⟩|hw)
    · exact ⟨z.2,by
        rw [completedRows,dite_eq_left hS]
        exact List.mem_append_left _ (List.mem_filter.mpr
          ⟨List.mem_map.mpr ⟨z,hz,Prod.ext hEq rfl⟩, decide_eq_true hBr⟩)⟩
    · exact decodedBank_has_mandatory T a S hS w hw

omit [LinearOrder J] in
theorem localRows_word_measurable (hRead : BorelRowWords T read)
    {r : ℕ} (S : Finset (Fin r)) (w : RelativelyFree T (Fin r)) :
    MeasurableSet {x : Fin r→J | ∃ v,(w,v)∈completedRows T (localReadFor T read x) S} := by
  by_cases h : 0<S.card ∧ S.card≤n+1
  · let k := supportArity S h
    let e := sortedSupport S h
    let f : (Fin r→J)→(Fin (k.val+1)→J) := fun x=>x ∘ e
    have hf : Measurable f := Measurable.of_eval fun i=>measurable_pi_apply (e i)
    let wordGood (u : RelativelyFree T (Fin (k.val+1))) :=
      relFreeIncluded T e.toEmbedding u=w ∧ w∈(freeDeletable T (Fin r)).finiteCuts.brunnian S
    have hM : MeasurableSet {x : Fin r→J |
        ∃ z∈(read k (f x) k), wordGood z.1} := by
      have he : {x : Fin r→J | ∃ z∈(read k (f x) k), wordGood z.1}=
          ⋃ j : ℕ, ⋃ u : {u : RelativelyFree T (Fin (k.val+1)) // wordGood u},
            f ⁻¹' {t : Fin (k.val+1)→J | j<((read k t) k).length} ∩
              f ⁻¹' {t : Fin (k.val+1)→J | (((read k t) k).getD j (1,1)).1=u.val} := by
        ext x
        simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_preimage,Subtype.exists]
        constructor
        · rintro ⟨z,hz,hw⟩
          obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hz
          refine ⟨j,((read k (f x) k)[j]).1,hw,hj,?_⟩
          rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
          rfl
        · rintro ⟨j,u,hu,hj,he⟩
          refine ⟨(read k (f x) k)[j],List.getElem_mem hj,?_⟩
          rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj] at he
          exact he.symm ▸ hu
      rw [he]
      let _ := finite_relativelyFree_countable T (k.val+1)
      exact MeasurableSet.iUnion fun j=>MeasurableSet.iUnion fun u=>
        (hf (hRead.index k j)).inter (hf (hRead.word k j u.val))
    have he : {x : Fin r→J | ∃ v,(w,v)∈completedRows T (localReadFor T read x) S}=
      {x : Fin r→J | ∃ z∈(read k (f x) k),wordGood z.1} ∪
      {x : Fin r→J | w∈(freeDeletable T (Fin r)).mandatoryWords n S} := by
      ext x
      exact completedRows_words_iff T (localReadFor T read x) S h w
    rw [he]
    apply hM.union
    by_cases hw : w∈(freeDeletable T (Fin r)).mandatoryWords n S <;> simp [hw]
  · have he : {x : Fin r→J | ∃ v,(w,v)∈completedRows T (localReadFor T read x) S}=∅ := by
      ext x
      change (∃ d,(w,d)∈completedRows T (localReadFor T read x) S) ↔ False
      rw [completedRows,dite_eq_right h]
      simp
    rw [he]
    exact MeasurableSet.empty

omit [LinearOrder J] in
theorem localKernel_word_measurable (hRead : BorelRowWords T read)
    {r : ℕ} (w : RelativelyFree T (Fin r)) :
    MeasurableSet {x : Fin r→J | w∈(decodedBank T (localReadFor T read x)).normalKernel} := by
  have hRows (v : RelativelyFree T (Fin r)) :
      MeasurableSet {x : Fin r→J | v∈(decodedBank T (localReadFor T read x)).allWords} := by
    have he : {x : Fin r→J | v∈(decodedBank T (localReadFor T read x)).allWords}=
      ⋃ S : Finset (Fin r),{x : Fin r→J | ∃ d,(v,d)∈completedRows T (localReadFor T read x) S} := by
      ext x
      change (∃ S : Finset (Fin r),∃ d,(v,d)∈completedRows T (localReadFor T read x) S) ↔ _
      rw [Set.mem_iUnion]
      rfl
    rw [he]
    exact MeasurableSet.iUnion fun S=>localRows_word_measurable T read hRead S v
  let _ := finite_relativelyFree_countable T r
  exact normalClosure_measurable _ hRows w

omit [LinearOrder J] in
theorem localCommutator_word_measurable (hRead : BorelRowWords T read)
    {r : ℕ} (w : RelativelyFree T (Fin r)) :
    MeasurableSet {x : Fin r→J | w∈kernelCommutator (decodedBank T (localReadFor T read x)).normalKernel} := by
  have he : {x : Fin r→J | w∈kernelCommutator (decodedBank T (localReadFor T read x)).normalKernel}=
      {x : Fin r→J | w∈Subgroup.normalClosure
        (commutatorRows (decodedBank T (localReadFor T read x)).normalKernel)} := by
    ext x
    exact Eq.to_iff (congrArg (fun H : Subgroup (RelativelyFree T (Fin r))=>w∈H)
      (kernelCommutator_eq_normal_search (decodedBank T (localReadFor T read x)).normalKernel))
  rw [he]
  let _ := finite_relativelyFree_countable T r
  exact normal_commutator_search_borel _ (localKernel_word_measurable T read hRead) w

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.localKernel_word_measurable
#print axioms InvariantsUniversality.Deletion.EquationalGroups.localCommutator_word_measurable

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open scoped Classical
open BorelWordTests
noncomputable section
open Classical

variable {J V : Type} [LinearOrder J] [MeasurableSpace J] [CommGroup V] (T : Set Law) {n : ℕ}
variable (read : ∀ k : Fin (n+1),(Fin (k.val+1)→J)→PayloadPalette T V (n+1))

def quotientCutFamily : FiniteCuts J (RelativelyFree T J⧸(decodedBank T read).normalKernel) :=
  ((freeDeletable T J).quotientMarking (decodedBank T read).normalKernel
    (decodedBank T read).normalKernel_deletionInvariant).finiteCuts

abbrev QuotientOfBank := RelativelyFree T J⧸(decodedBank T read).normalKernel
abbrev quotientBankProj : RelativelyFree T J→*QuotientOfBank T read :=
  QuotientGroup.mk' (decodedBank T read).normalKernel

local notation "Q" => QuotientOfBank T read
local notation "pr" => quotientBankProj T read
local notation "Dq" => quotientCutFamily T read

omit [MeasurableSpace J] in
theorem quotient_cut_reads (S : Finset J) (w : RelativelyFree T J) :
    (Dq).cut S (pr w)=pr ((freeDeletable T J).restrict S w) := by
  let G := freeDeletable T J
  let E := G.quotientMarking (decodedBank T read).normalKernel (decodedBank T read).normalKernel_deletionInvariant
  change E.restrict S (pr w)=pr (G.restrict S w)
  have he : (E.restrict S).comp pr=(pr).comp (G.restrict S) := by
    apply relativelyFree_ext T
    intro i
    change E.restrict S (E.gen i)=pr (G.restrict S (G.gen i))
    rw [E.restrict_gen,G.restrict_gen]
    by_cases hi : i∈S
    · rw [ite_eq_left hi,ite_eq_left hi]
      rfl
    · rw [ite_eq_right hi,ite_eq_right hi,map_one]
  exact congrArg (fun f : RelativelyFree T J→*Q=>f w) he

def localKeep {r : ℕ} (x : Fin r→J) (w : RelativelyFree T (Fin r)) : Finset (Fin r) :=
  Finset.univ.filter (fun i=>
    (freeDeletable T (Fin r)).drop i w / w∉(decodedBank T (localReadFor T read x)).normalKernel)

omit [LinearOrder J] in
theorem localKeep_mem_measurable (hRead : BorelRowWords T read)
    {r : ℕ} (w : RelativelyFree T (Fin r)) (i : Fin r) :
    MeasurableSet {x : Fin r→J | i∈localKeep T read x w} := by
  change MeasurableSet {x : Fin r→J | i∈Finset.univ.filter (fun j=>
    (freeDeletable T (Fin r)).drop j w / w∉(decodedBank T (localReadFor T read x)).normalKernel)}
  have he : {x : Fin r→J | i∈Finset.univ.filter (fun j=>
    (freeDeletable T (Fin r)).drop j w / w∉(decodedBank T (localReadFor T read x)).normalKernel)}=
    {x : Fin r→J | (freeDeletable T (Fin r)).drop i w / w∈
      (decodedBank T (localReadFor T read x)).normalKernel}ᶜ := by
    ext x
    simp
  rw [he]
  exact (localKernel_word_measurable T read hRead _).compl

omit [LinearOrder J] in
theorem localKeep_measurable (hRead : BorelRowWords T read) {r : ℕ} (w : RelativelyFree T (Fin r)) :
    let _ : MeasurableSpace (Finset (Fin r)) := ⊤
    Measurable (fun x : Fin r→J=>localKeep T read x w) := by
  let _ : MeasurableSpace (Finset (Fin r)) := ⊤
  apply measurable_by_countable_fibres
  intro U
  have he : {x : Fin r→J | localKeep T read x w=U}=
    ⋂ i : Fin r,{x : Fin r→J | i∈localKeep T read x w ↔ i∈U} := by
    ext x
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    exact ⟨fun h i=>h ▸ Iff.rfl,fun h=>Finset.ext h⟩
  rw [he]
  apply MeasurableSet.iInter
  intro i
  by_cases h : i∈U
  · simpa only [h,iff_true] using localKeep_mem_measurable T read hRead w i
  · simp only [h,iff_false]
    exact (localKeep_mem_measurable T read hRead w i).compl

omit [MeasurableSpace J] in
theorem localKeep_equals_leastSupport {r : ℕ} (x : Fin r↪o J) (w : RelativelyFree T (Fin r)) :
    (localKeep T read x w).map x.toEmbedding=(Dq).leastSupport (pr (relFreeIncluded T x.toEmbedding w)) := by
  let e := x.toEmbedding
  let f := relFreeIncluded T e
  let g := relFreeRetracted T e
  let S := imageSupport e
  let q := pr (f w)
  have hKeep : (Dq).Supports S q := by
    change (Dq).cut S (pr (f w))=pr (f w)
    rw [quotient_cut_reads]
    have he := relFree_comp_retract_is_restrict T e S (imageSupport_range e)
    rw [←he,MonoidHom.comp_apply,relFreeRetraction_left_inverse]
  have hSub := (Dq).leastSupport_subset hKeep
  have hR (i : Fin r) :
      (Dq).cut (S.erase (e i)) q=
        pr (f ((freeDeletable T (Fin r)).drop i w)) := by
    let G := freeDeletable T J
    change (Dq).cut (S.erase (e i)) (pr (f w))=_
    rw [quotient_cut_reads]
    have hh := G.restrict_drop_agrees S (e i)
    rw [←hh,MonoidHom.comp_apply,←relFree_comp_retract_is_restrict T e S (imageSupport_range e),
      MonoidHom.comp_apply,relFreeRetraction_left_inverse]
    exact congrArg (fun F : RelativelyFree T (Fin r)→*RelativelyFree T J=>pr (F w))
      (included_drop T e i).symm
  have hTest (i : Fin r) :
      (Dq).cut (S.erase (e i)) q=q ↔
        (freeDeletable T (Fin r)).drop i w / w∈(decodedBank T (localReadFor T read x)).normalKernel := by
    rw [hR]
    change pr (f ((freeDeletable T (Fin r)).drop i w))=pr (f w) ↔ _
    have hEq : pr (f ((freeDeletable T (Fin r)).drop i w))=pr (f w) ↔
        f ((freeDeletable T (Fin r)).drop i w) / f w∈(decodedBank T read).normalKernel :=
      QuotientGroup.eq_iff_div_mem
    rw [hEq,←map_div]
    exact (included_mem_actualKernel_iff T read e _).trans (by
      rw [projectedRows_pullback T read x]
      rfl)
  ext j
  constructor
  · intro hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    by_contra hn
    have hL : (Dq).leastSupport q⊆S.erase (e i) :=
      fun _ h=>Finset.mem_erase.mpr ⟨fun he=>hn (he ▸ h),hSub h⟩
    exact (Finset.mem_filter.mp hi).2 ((hTest i).mp
      ((Dq).support_mono hL ((Dq).leastSupport_has q).2))
  · intro hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp (hSub hj)
    refine Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    intro h
    exact Finset.notMem_erase (e i) S ((Dq).leastSupport_subset ((hTest i).mpr h) hj)

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.localKeep_equals_leastSupport
#print axioms InvariantsUniversality.Deletion.EquationalGroups.localKeep_measurable

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open scoped Classical
open BorelWordTests
noncomputable section
open Classical

variable (T : Set Law)

def wordsEnumerate (r : ℕ) : ℕ→RelativelyFree T (Fin r) :=
  let _ := finite_relativelyFree_countable T r
  fun
  | 0 => 1
  | k+1 => (exists_surjective_nat (RelativelyFree T (Fin r))).choose k

theorem wordsEnumerate_onto (r : ℕ) : Function.Surjective (wordsEnumerate T r) := by
  let _ := finite_relativelyFree_countable T r
  intro w
  obtain ⟨k,hk⟩ := (exists_surjective_nat (RelativelyFree T (Fin r))).choose_spec w
  exact ⟨k+1,hk⟩

variable {J V : Type} [LinearOrder J] [MeasurableSpace J] [CommGroup V] {n : ℕ}
variable (read : ∀ k : Fin (n+1),(Fin (k.val+1)→J)→PayloadPalette T V (n+1))

local notation "Q" => QuotientOfBank T read
local notation "pr" => quotientBankProj T read
local notation "Dq" => quotientCutFamily T read

def sortedRoster (S : Finset J) : Fin S.card↪o J := S.orderEmbOfFin rfl

omit [MeasurableSpace J] in
theorem quotientWord_of_local_inclusion (S : Finset J) (w : RelativelyFree T (Fin S.card)) :
    (Dq).Supports S (pr (relFreeIncluded T (sortedRoster S).toEmbedding w)) := by
  let f := relFreeIncluded T (sortedRoster S).toEmbedding
  let g := relFreeRetracted T (sortedRoster S).toEmbedding
  change (Dq).cut S (pr (f w))=pr (f w)
  rw [quotient_cut_reads,←relFree_comp_retract_is_restrict T (sortedRoster S).toEmbedding S
    (Finset.range_orderEmbOfFin S rfl),MonoidHom.comp_apply,relFreeRetraction_left_inverse]

def quotientWords : (Dq).CountableWords where
  word S k := pr (relFreeIncluded T (sortedRoster S).toEmbedding (wordsEnumerate T S.card k))
  word_supported S k := quotientWord_of_local_inclusion T read S (wordsEnumerate T S.card k)
  word_surjective S q hq := by
    obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective (decodedBank T read).normalKernel q
    let f := relFreeIncluded T (sortedRoster S).toEmbedding
    let g := relFreeRetracted T (sortedRoster S).toEmbedding
    obtain ⟨k,hk⟩ := wordsEnumerate_onto T S.card (g w)
    refine ⟨k,?_⟩
    change pr (f (wordsEnumerate T S.card k))=pr w
    rw [hk]
    change pr ((f.comp g) w)=_
    rw [relFree_comp_retract_is_restrict T (sortedRoster S).toEmbedding S (Finset.range_orderEmbOfFin S rfl)]
    exact (quotient_cut_reads T read S w).symm.trans hq

abbrev PaddedWord (J : Type) := ℕ × (ℕ→J) × ℕ

def paddedArray {r : ℕ} (j₀ : J) (x : Fin r→J) : ℕ→J :=
  fun i=>if hi : i<r then x ⟨i,hi⟩ else j₀

omit [LinearOrder J] [MeasurableSpace J] in
theorem paddedArray_read {r : ℕ} (j₀ : J) (x : Fin r→J) (i : Fin r) :
    paddedArray j₀ x i.val=x i := by simp [paddedArray,i.isLt]

def paddedRepresentative (j₀ : J) (q : Q) : PaddedWord J :=
  let S := (Dq).leastSupport q
  (S.card,paddedArray j₀ (sortedRoster S),(Dq).minWord (quotientWords T read) q)

def rawWordEval (z : PaddedWord J) : RelativelyFree T J :=
  liftMarking T (relativelyFree_models T J) (fun i : Fin z.1 =>markedGenerator T J (z.2.1 i.val)) (wordsEnumerate T z.1 z.2.2)

omit [MeasurableSpace J] in
theorem paddedRepresentative_reads (j₀ : J) (q : Q) :
    pr (rawWordEval T (paddedRepresentative T read j₀ q))=q := by
  let S := (Dq).leastSupport q
  let k := (Dq).minWord (quotientWords T read) q
  have he : (fun i : Fin S.card=>paddedArray j₀ (sortedRoster S) i.val)=fun i=>sortedRoster S i :=
    funext (paddedArray_read j₀ (sortedRoster S))
  change pr (liftMarking T (relativelyFree_models T J)
    (fun i : Fin S.card=>markedGenerator T J (paddedArray j₀ (sortedRoster S) i.val)) (wordsEnumerate T S.card k))=q
  rw [show (fun i : Fin S.card=>markedGenerator T J (paddedArray j₀ (sortedRoster S) i.val))=
      (fun i=>markedGenerator T J (sortedRoster S i)) from congrArg (fun e=>markedGenerator T J ∘ e) he]
  exact (Dq).minWord_read (quotientWords T read) q

def localLeastWord {r : ℕ} (U : Finset (Fin r)) (w : RelativelyFree T (Fin r))
    (x : Fin r→J) : ℕ :=
  leastHit (fun x k=>
    relFreeIncluded T (sortedRoster U).toEmbedding (wordsEnumerate T U.card k) / w∈
      (decodedBank T (localReadFor T read x)).normalKernel) x

omit [LinearOrder J] in
theorem localLeastWord_measurable (hRead : BorelRowWords T read) {r : ℕ}
    (U : Finset (Fin r)) (w : RelativelyFree T (Fin r)) :
    Measurable (localLeastWord T read U w) :=
  leastHit_measurable _ (fun _=>localKernel_word_measurable T read hRead _)

omit [MeasurableSpace J] in
theorem local_sorted_quotientWord {r : ℕ} (x : Fin r↪o J) (U : Finset (Fin r)) (k : ℕ) :
    (quotientWords T read).word (U.map x.toEmbedding) k =
      pr (relFreeIncluded T x.toEmbedding
        (relFreeIncluded T (sortedRoster U).toEmbedding (wordsEnumerate T U.card k))) := by
  have hC : (U.map x.toEmbedding).card=U.card := Finset.card_map _
  generalize hR : (U.map x.toEmbedding) = R at *
  have hSorted : R.orderEmbOfFin hC=(sortedRoster U).trans x := by
    subst R
    exact sorted_support_map x U rfl
  have hAux (r₀ : ℕ) (h₀ : R.card=r₀) :
      (quotientWords T read).word R k =
        pr (relFreeIncluded T (R.orderEmbOfFin h₀).toEmbedding (wordsEnumerate T r₀ k)) := by
    subst r₀
    rfl
  rw [hAux U.card hC,hSorted]
  exact congrArg (fun f : RelativelyFree T (Fin U.card)→*RelativelyFree T J => pr (f (wordsEnumerate T U.card k)))
    (included_comp T (sortedRoster U).toEmbedding x.toEmbedding).symm

omit [MeasurableSpace J] in
theorem localLeastWord_reads {r : ℕ} (x : Fin r↪o J) (w : RelativelyFree T (Fin r)) :
    localLeastWord T read (localKeep T read x w) w x=
      (Dq).minWord (quotientWords T read) (pr (relFreeIncluded T x.toEmbedding w)) := by
  let U := localKeep T read x w
  let q := pr (relFreeIncluded T x.toEmbedding w)
  have hU : U.map x.toEmbedding=(Dq).leastSupport q := localKeep_equals_leastSupport T read x w
  let P := fun k=>(quotientWords T read).word (U.map x.toEmbedding) k=q
  have hTest (k : ℕ) : P k ↔
      relFreeIncluded T (sortedRoster U).toEmbedding (wordsEnumerate T U.card k) / w∈
        (decodedBank T (localReadFor T read x)).normalKernel := by
    change (quotientWords T read).word (U.map x.toEmbedding) k=q ↔ _
    rw [local_sorted_quotientWord T read x U k]
    change pr (relFreeIncluded T x.toEmbedding
      (relFreeIncluded T (sortedRoster U).toEmbedding (wordsEnumerate T U.card k)))=
        pr (relFreeIncluded T x.toEmbedding w) ↔ _
    let z := relFreeIncluded T (sortedRoster U).toEmbedding (wordsEnumerate T U.card k)
    let f := relFreeIncluded T x.toEmbedding
    have hEq : pr (f z)=pr (f w) ↔ f z / f w∈(decodedBank T read).normalKernel :=
      QuotientGroup.eq_iff_div_mem
    rw [hEq,←map_div,included_mem_actualKernel_iff,projectedRows_pullback]
    rfl
  have hE : ∃ k,P k := ⟨(Dq).minWord (quotientWords T read) q,by
    change (quotientWords T read).word (U.map x.toEmbedding) ((Dq).minWord (quotientWords T read) q)=q
    rw [hU]
    exact (Dq).minWord_read (quotientWords T read) q⟩
  have hW : ∃ k,relFreeIncluded T (sortedRoster U).toEmbedding (wordsEnumerate T U.card k) / w∈
        (decodedBank T (localReadFor T read x)).normalKernel := by
    obtain ⟨k,hk⟩ := hE
    exact ⟨k,(hTest k).mp hk⟩
  change localLeastWord T read U w x=(Dq).minWord (quotientWords T read) q
  rw [localLeastWord,leastHit,dite_eq_left hW]
  apply (Nat.find_eq_iff hW).2
  refine ⟨(hTest _).mp (by
    change (quotientWords T read).word (U.map x.toEmbedding) ((Dq).minWord (quotientWords T read) q)=q
    rw [hU]
    exact (Dq).minWord_read (quotientWords T read) q),?_⟩
  intro k hk h
  have hs : (quotientWords T read).word ((Dq).leastSupport q) k=q := by
    rw [←hU]
    exact (hTest k).mpr h
  have hm := ((Dq).canonicalWord (quotientWords T read) q).property.2
  change ∀ j < (Dq).minWord (quotientWords T read) q, (quotientWords T read).word ((Dq).leastSupport q) j≠
    (quotientWords T read).word ((Dq).leastSupport q) ((Dq).minWord (quotientWords T read) q) at hm
  rw [(Dq).minWord_read (quotientWords T read) q] at hm
  exact hm k hk hs

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.localLeastWord_reads
#print axioms InvariantsUniversality.Deletion.EquationalGroups.paddedRepresentative_reads

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open scoped Classical
open BorelWordTests
noncomputable section
open Classical

variable (T : Set Law)
variable {J V : Type} [LinearOrder J] [MeasurableSpace J] [CommGroup V] {n : ℕ}
variable (read : ∀ k : Fin (n+1),(Fin (k.val+1)→J)→PayloadPalette T V (n+1))

local notation "Q" => QuotientOfBank T read
local notation "pr" => quotientBankProj T read
local notation "Dq" => quotientCutFamily T read

def sortedNormalize (j₀ : J) {r : ℕ} (w : RelativelyFree T (Fin r)) (x : Fin r→J) : PaddedWord J :=
  let U := localKeep T read x w
  (U.card,paddedArray j₀ (x ∘ sortedRoster U),localLeastWord T read U w x)

omit [LinearOrder J] in
theorem paddedArray_measurable (j₀ : J) (r : ℕ) :
    Measurable (paddedArray (r:=r) j₀) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i<r
  · simpa only [paddedArray,dite_eq_left hi] using
      (measurable_pi_apply (⟨i,hi⟩ : Fin r) : Measurable (fun x : Fin r→J=>x ⟨i,hi⟩))
  · simpa only [paddedArray,dite_eq_right hi] using
      (measurable_const : Measurable (fun _ : Fin r→J=>j₀))

omit [LinearOrder J] in
theorem sortedNormalize_measurable (hRead : BorelRowWords T read)
    (j₀ : J) {r : ℕ} (w : RelativelyFree T (Fin r)) : Measurable (sortedNormalize T read j₀ w) := by
  let _ : MeasurableSpace (Finset (Fin r)) := ⊤
  let _ : DiscreteMeasurableSpace (Finset (Fin r)) := ⟨fun _=>trivial⟩
  refine measurable_evaluate_countable _ (localKeep_measurable T read hRead w)
    (fun U x=>(U.card,paddedArray j₀ (x ∘ sortedRoster U),localLeastWord T read U w x)) ?_ (fun _=>rfl)
  intro U
  have hA : Measurable (fun x : Fin r→J=>x ∘ sortedRoster U) :=
    Measurable.of_eval fun i=>measurable_pi_apply _
  exact measurable_const.prodMk
    (((paddedArray_measurable j₀ U.card).comp hA).prodMk (localLeastWord_measurable T read hRead U w))

omit [MeasurableSpace J] in
theorem paddedRoster_map {r : ℕ} (x : Fin r↪o J)
    (U : Finset (Fin r)) (j₀ : J) :
    ((U.map x.toEmbedding).card,paddedArray j₀ (sortedRoster (U.map x.toEmbedding)))=
      (U.card,paddedArray j₀ (x ∘ sortedRoster U)) := by
  let S := U.map x.toEmbedding
  have hC : S.card=U.card := Finset.card_map _
  have hAux (k : ℕ) (hk : S.card=k) :
      (S.card,paddedArray j₀ (sortedRoster S))=(k,paddedArray j₀ (S.orderEmbOfFin hk)) := by
    subst k
    rfl
  rw [hAux U.card hC]
  have hSort : S.orderEmbOfFin hC=(sortedRoster U).trans x :=
    sorted_support_map x U rfl
  rw [hSort]
  rfl

omit [MeasurableSpace J] in
theorem sortedNormalize_exact (j₀ : J) {r : ℕ} (x : Fin r↪o J) (w : RelativelyFree T (Fin r)) :
    sortedNormalize T read j₀ w x=
      paddedRepresentative T read j₀ (pr (relFreeIncluded T x.toEmbedding w)) := by
  let U := localKeep T read x w
  let q := pr (relFreeIncluded T x.toEmbedding w)
  have hU : U.map x.toEmbedding=(Dq).leastSupport q:=localKeep_equals_leastSupport T read x w
  have hK := localLeastWord_reads T read x w
  change (U.card,paddedArray j₀ (x ∘ sortedRoster U),localLeastWord T read U w x)=
    (((Dq).leastSupport q).card,paddedArray j₀ (sortedRoster ((Dq).leastSupport q)),
      (Dq).minWord (quotientWords T read) q)
  have hP := paddedRoster_map x U j₀
  rw [←hU]
  have h1 : U.card=(U.map x.toEmbedding).card := congrArg (fun p : ℕ × (ℕ→J)=>p.1) hP.symm
  have h2 : paddedArray j₀ (x ∘ sortedRoster U)=paddedArray j₀ (sortedRoster (U.map x.toEmbedding)) :=
    congrArg (fun p : ℕ × (ℕ→J)=>p.2) hP.symm
  exact Prod.ext h1 (Prod.ext h2 hK)

def relativeReindex {α β : Type} (f : α→β) : RelativelyFree T α→*RelativelyFree T β :=
  liftMarking T (relativelyFree_models T β) (fun i=>markedGenerator T β (f i))

def normalizeRawOn {r : ℕ} (j₀ : J) (w : RelativelyFree T (Fin r)) (x : Fin r→J) : PaddedWord J :=
  let s := enumerateTupleShape r (tupleShapeIndex x)
  sortedNormalize T read j₀ (relativeReindex T s.2.2 w) (x ∘ s.2.1)

theorem normalizeRawOn_measurable [MeasurableEq J] (hOrd : MeasurableSet {z : J×J | z.1<z.2})
    (hRead : BorelRowWords T read) {r : ℕ} (j₀ : J) (w : RelativelyFree T (Fin r)) :
    Measurable (normalizeRawOn T read j₀ w) := by
  refine measurable_evaluate_countable _ (tupleShapeIndex_measurable hOrd r) (fun k x=>
    let s := enumerateTupleShape r k
    sortedNormalize T read j₀ (relativeReindex T s.2.2 w) (x ∘ s.2.1)) ?_ (fun _=>rfl)
  intro k
  exact (sortedNormalize_measurable T read hRead _ _).comp (Measurable.of_eval fun _=>measurable_pi_apply _)

omit [MeasurableSpace J] in
theorem normalizeRawOn_exact {r : ℕ} (j₀ : J) (w : RelativelyFree T (Fin r)) (x : Fin r→J) :
    normalizeRawOn T read j₀ w x=paddedRepresentative T read j₀
      (pr (liftMarking T (relativelyFree_models T J) (markedGenerator T J ∘ x) w)) := by
  let s := enumerateTupleShape r (tupleShapeIndex x)
  have hS : s.Valid x := tupleShapeIndex_valid x
  let e : Fin s.1↪o J := OrderEmbedding.ofStrictMono (x ∘ s.2.1) hS.1
  change sortedNormalize T read j₀ (relativeReindex T s.2.2 w) e=_
  rw [sortedNormalize_exact T read j₀ e]
  apply congrArg (fun w=>paddedRepresentative T read j₀ (pr w))
  have he : (relFreeIncluded T e.toEmbedding).comp (relativeReindex T s.2.2)=
      liftMarking T (relativelyFree_models T J) (markedGenerator T J ∘ x) := by
    apply relativelyFree_ext T
    intro i
    change markedGenerator T J (x (s.2.1 (s.2.2 i)))=markedGenerator T J (x i)
    rw [hS.2 i]
  exact congrArg (fun f : RelativelyFree T (Fin r)→*RelativelyFree T J=>f w) he

def normalizeRaw (j₀ : J) (z : PaddedWord J) : PaddedWord J :=
  normalizeRawOn T read j₀ (wordsEnumerate T z.1 z.2.2) (fun i : Fin z.1=>z.2.1 i.val)

theorem normalizeRaw_measurable [MeasurableEq J] (hOrd : MeasurableSet {z : J×J | z.1<z.2})
    (hRead : BorelRowWords T read) (j₀ : J) :
    Measurable (normalizeRaw T read j₀) := by
  refine measurable_evaluate_countable _
    (measurable_fst.prodMk measurable_snd.snd : Measurable (fun z : PaddedWord J=>(z.1,z.2.2)))
    (fun k z=>normalizeRawOn T read j₀ (wordsEnumerate T k.1 k.2) (fun i : Fin k.1=>z.2.1 i.val))
    ?_ (fun _=>rfl)
  intro k
  exact (normalizeRawOn_measurable T read hOrd hRead j₀ _).comp
    (Measurable.of_eval fun i=>(measurable_pi_apply i.val).comp measurable_snd.fst)

omit [MeasurableSpace J] in
theorem normalizeRaw_exact (j₀ : J) (z : PaddedWord J) :
    normalizeRaw T read j₀ z=paddedRepresentative T read j₀ (pr (rawWordEval T z)) :=
  normalizeRawOn_exact T read j₀ _ _

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.normalizeRaw_exact
#print axioms InvariantsUniversality.Deletion.EquationalGroups.normalizeRaw_measurable

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open scoped Classical
open BorelWordTests
noncomputable section
open Classical

variable (T : Set Law)

def wordIndex {r : ℕ} (w : RelativelyFree T (Fin r)) : ℕ := Classical.choose (wordsEnumerate_onto T r w)

theorem wordIndex_reads {r : ℕ} (w : RelativelyFree T (Fin r)) :
    wordsEnumerate T r (wordIndex T w)=w := Classical.choose_spec (wordsEnumerate_onto T r w)

variable {J V : Type} [LinearOrder J] [MeasurableSpace J] [CommGroup V] {n : ℕ}
variable (read : ∀ k : Fin (n+1),(Fin (k.val+1)→J)→PayloadPalette T V (n+1))

local notation "Q₀" => QuotientOfBank T read
local notation "pr" => quotientBankProj T read

def appendNames (x y : PaddedWord J) : ℕ→J :=
  fun i=>if i<x.1 then x.2.1 i else y.2.1 (i-x.1)

def rawProduct (x y : PaddedWord J) : PaddedWord J :=
  (x.1+y.1,appendNames x y,wordIndex T
    (relativeReindex T (Fin.castAdd y.1) (wordsEnumerate T x.1 x.2.2) *
      relativeReindex T (Fin.natAdd x.1) (wordsEnumerate T y.1 y.2.2)))

def rawInverse (x : PaddedWord J) : PaddedWord J :=
  (x.1,x.2.1,wordIndex T (wordsEnumerate T x.1 x.2.2)⁻¹)

theorem liftMarking_reindex {A B G : Type} [Group G] (hG : Models T G) (e : A→B) (x : B→G) :
    (liftMarking T hG x).comp (relativeReindex T e)=liftMarking T hG (x ∘ e) := by
  apply relativelyFree_ext T
  intro i
  simp only [MonoidHom.comp_apply,relativeReindex,liftMarking_gen,Function.comp_apply]

omit [LinearOrder J] [MeasurableSpace J] in
theorem rawWordEval_product (x y : PaddedWord J) :
    rawWordEval T (rawProduct T x y)=rawWordEval T x*rawWordEval T y := by
  let z : Fin (x.1+y.1)→J := fun i=>appendNames x y i.val
  let hJ := relativelyFree_models T J
  let w := wordsEnumerate T x.1 x.2.2
  let v := wordsEnumerate T y.1 y.2.2
  let a : Fin x.1→Fin (x.1+y.1) := Fin.castAdd y.1
  let b : Fin y.1→Fin (x.1+y.1) := Fin.natAdd x.1
  have ha : z ∘ a=fun i : Fin x.1=>x.2.1 i.val := by
    funext i
    change (if i.val<x.1 then x.2.1 i.val else y.2.1 (i.val-x.1))=_
    rw [ite_eq_left i.isLt]
  have hb : z ∘ b=fun i : Fin y.1=>y.2.1 i.val := by
    funext i
    change (if x.1+i.val<x.1 then x.2.1 (x.1+i.val) else y.2.1 (x.1+i.val-x.1))=_
    rw [ite_eq_right (by omega : ¬x.1+i.val<x.1),Nat.add_sub_cancel_left]
  change liftMarking T hJ (markedGenerator T J ∘ z) (wordsEnumerate T (x.1+y.1) (wordIndex T (relativeReindex T a w*relativeReindex T b v)))=_
  rw [wordIndex_reads,map_mul]
  change (((liftMarking T hJ (markedGenerator T J ∘ z)).comp (relativeReindex T a)) w)*
    (((liftMarking T hJ (markedGenerator T J ∘ z)).comp (relativeReindex T b)) v)=_
  rw [liftMarking_reindex,liftMarking_reindex]
  change liftMarking T hJ (markedGenerator T J ∘ (z ∘ a)) w *
    liftMarking T hJ (markedGenerator T J ∘ (z ∘ b)) v=_
  rw [ha,hb]
  rfl

omit [LinearOrder J] [MeasurableSpace J] in
theorem rawWordEval_inverse (x : PaddedWord J) :
    rawWordEval T (rawInverse T x)=(rawWordEval T x)⁻¹ := by
  change liftMarking T (relativelyFree_models T J) (fun i : Fin x.1 =>markedGenerator T J (x.2.1 i.val))
      (wordsEnumerate T x.1 (wordIndex T (wordsEnumerate T x.1 x.2.2)⁻¹))=_
  rw [wordIndex_reads,map_inv]
  rfl

omit [LinearOrder J] in
theorem rawProduct_measurable : Measurable (fun p : PaddedWord J×PaddedWord J=>rawProduct T p.1 p.2) := by
  let key (p : PaddedWord J×PaddedWord J) := (p.1.1,p.2.1,p.1.2.2,p.2.2.2)
  have hk : Measurable key :=
    measurable_fst.fst.prodMk (measurable_snd.fst.prodMk
      (measurable_fst.snd.snd.prodMk measurable_snd.snd.snd))
  refine measurable_evaluate_countable _ hk (fun z p=>
    (z.1+z.2.1,(fun i=>if i<z.1 then p.1.2.1 i else p.2.2.1 (i-z.1)),
      wordIndex T (relativeReindex T (Fin.castAdd z.2.1) (wordsEnumerate T z.1 z.2.2.1) *
      relativeReindex T (Fin.natAdd z.1) (wordsEnumerate T z.2.1 z.2.2.2)))) ?_ (fun _=>rfl)
  intro z
  refine measurable_const.prodMk ((Measurable.of_eval fun i=>?_).prodMk measurable_const)
  by_cases h : i<z.1
  · simpa only [ite_eq_left h,Function.comp_def] using (measurable_pi_apply i).comp measurable_fst.snd.fst
  · simpa only [ite_eq_right h,Function.comp_def] using (measurable_pi_apply (i-z.1)).comp measurable_snd.snd.fst

omit [LinearOrder J] in
theorem rawInverse_measurable : Measurable (rawInverse (J:=J) T) := by
  let key (p : PaddedWord J) := (p.1,p.2.2)
  have hk : Measurable key := measurable_fst.prodMk measurable_snd.snd
  refine measurable_evaluate_countable _ hk (fun z p=>(z.1,p.2.1,wordIndex T (wordsEnumerate T z.1 z.2)⁻¹))
    (fun _=>measurable_const.prodMk (measurable_snd.fst.prodMk measurable_const)) (fun _=>rfl)

def CanonicalQuotient (j₀ : J) := {z : PaddedWord J // normalizeRaw T read j₀ z=z}

omit [MeasurableSpace J] in
theorem paddedRepresentative_stable (j₀ : J) (q : Q₀) :
    normalizeRaw T read j₀ (paddedRepresentative T read j₀ q)=paddedRepresentative T read j₀ q := by
  rw [normalizeRaw_exact,paddedRepresentative_reads]

def canonQuotientEquiv (j₀ : J) : CanonicalQuotient T read j₀ ≃ Q₀ where
  toFun z := pr (rawWordEval T z.val)
  invFun q := ⟨paddedRepresentative T read j₀ q,paddedRepresentative_stable T read j₀ q⟩
  left_inv z := Subtype.ext ((normalizeRaw_exact T read j₀ z.val).symm.trans z.property)
  right_inv := paddedRepresentative_reads T read j₀

instance (j₀ : J) : Group (CanonicalQuotient T read j₀) := (canonQuotientEquiv T read j₀).group

def canonQuotientMulEquiv (j₀ : J) : CanonicalQuotient T read j₀ ≃* Q₀ where
  toEquiv := canonQuotientEquiv T read j₀
  map_mul' _ _ := (canonQuotientEquiv T read j₀).apply_symm_apply _

instance (j₀ : J) : MeasurableSpace (CanonicalQuotient T read j₀) :=
  inferInstanceAs (MeasurableSpace {z : PaddedWord J // normalizeRaw T read j₀ z=z})

theorem CanonicalQuotient.standardBorel [StandardBorelSpace J]
    (hOrd : MeasurableSet {p : J×J | p.1<p.2}) (hRead : BorelRowWords T read) (j₀ : J) :
    StandardBorelSpace (CanonicalQuotient T read j₀) :=
  (measurableSet_eq_fun (normalizeRaw_measurable T read hOrd hRead j₀) measurable_id).standardBorel

omit [MeasurableSpace J] in
theorem canonicalQuotient_mul_read (j₀ : J) (x y : CanonicalQuotient T read j₀) :
    (x*y).val=normalizeRaw T read j₀ (rawProduct T x.val y.val) := by
  change paddedRepresentative T read j₀ (pr (rawWordEval T x.val)*pr (rawWordEval T y.val))=_
  rw [normalizeRaw_exact,rawWordEval_product,map_mul]

omit [MeasurableSpace J] in
theorem canonicalQuotient_inv_read (j₀ : J) (x : CanonicalQuotient T read j₀) :
    (x⁻¹).val=normalizeRaw T read j₀ (rawInverse T x.val) := by
  change paddedRepresentative T read j₀ (pr (rawWordEval T x.val))⁻¹=_
  rw [normalizeRaw_exact,rawWordEval_inverse,map_inv]

theorem canonicalQuotient_ops [StandardBorelSpace J]
    (hOrd : MeasurableSet {p : J×J | p.1<p.2}) (hRead : BorelRowWords T read) (j₀ : J) :
    Measurable (fun p : CanonicalQuotient T read j₀×CanonicalQuotient T read j₀=>p.1*p.2) ∧
      Measurable (fun q : CanonicalQuotient T read j₀=>q⁻¹) := by
  have hN := normalizeRaw_measurable T read hOrd hRead j₀
  constructor
  · -- Actual multiplication reduces to finite word concatenation followed by the least word normalization.
    apply Measurable.subtype_mk
    change Measurable (fun p : CanonicalQuotient T read j₀×CanonicalQuotient T read j₀=>(p.1*p.2).val)
    simp only [canonicalQuotient_mul_read]
    exact hN.comp ((rawProduct_measurable T).comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd)))
  · apply Measurable.subtype_mk
    change Measurable (fun q : CanonicalQuotient T read j₀=>(q⁻¹).val)
    simp only [canonicalQuotient_inv_read]
    exact hN.comp ((rawInverse_measurable T).comp measurable_subtype_coe)

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.CanonicalQuotient.standardBorel
#print axioms InvariantsUniversality.Deletion.EquationalGroups.canonicalQuotient_ops

@[expose] public section
namespace InvariantsUniversality.Deletion.CocycleRealization.Cocycle
universe u v
noncomputable section
variable {Q : Type u} {V : Type v} [Group Q] [CommGroup V] (C : Cocycle Q V)

instance [MeasurableSpace Q] [MeasurableSpace V] : MeasurableSpace C.TwistedType :=
  inferInstanceAs (MeasurableSpace (Q×V))

instance [MeasurableSpace Q] [MeasurableSpace V] [StandardBorelSpace Q] [StandardBorelSpace V] :
    StandardBorelSpace C.TwistedType :=
  inferInstanceAs (StandardBorelSpace (Q×V))

end
end InvariantsUniversality.Deletion.CocycleRealization.Cocycle

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open Cardinal InvariantsUniversality.BorelTensors
open scoped Cardinal Coordinates LevelDivision.Code LevelDivision SuccessiveRoots
open Coordinates LevelDivision.Code LevelDivision SuccessiveRoots
noncomputable section
open Classical

variable {A : Type} [CommGroup A] [MeasurableSpace A]

theorem evalWord_measurable {A' X I : Type*} [Group A'] [MeasurableSpace A'] [MeasurableSpace X]
    (hM : Measurable (fun p : A'×A'=>p.1*p.2))
    (hI : Measurable (fun a : A'=>a⁻¹)) (marks : I→X→A') (hm : ∀ i,Measurable (marks i))
    (w : FreeGroup I) : Measurable (fun x=>FreeGroup.lift (fun i=>marks i x) w) := by
  induction w using FreeGroup.induction_on with
  | one => simpa only [map_one] using (measurable_const : Measurable (fun _ : X=>(1 : A')))
  | of i => simpa only [FreeGroup.lift_apply_of] using hm i
  | inv_of i hi => simpa only [map_inv,Function.comp_def] using hI.comp hi
  | mul x y hx hy => simpa only [map_mul,Function.comp_def] using hM.comp (hx.prodMk hy)

theorem measurable_abelianLawPart [MeasurableSingletonClass A]
    (hM : Measurable (fun p : A×A=>p.1*p.2)) (hI : Measurable (fun a : A=>a⁻¹)) (T : Set Law) :
    MeasurableSet (abelianLawPart T A : Set A) := by
  have hC (n : ℕ) : Countable (FreeGroup (Fin n)) :=
    Cardinal.mk_le_aleph0_iff.mp (freeWord_card_le le_rfl (Cardinal.mk_le_aleph0_iff.mpr inferInstance))
  let _ (n : ℕ) := hC n
  let _ : Countable Law := inferInstance
  have he : (abelianLawPart T A : Set A)=
      ⋂ e : T,⋂ i : Fin e.val.1,{x | singleEval e.val i x=1} := by
    ext x
    simp only [Set.mem_iInter,Set.mem_ofPred_eq,SetLike.mem_coe]
    exact (abelianLawPart_read x).trans ⟨fun h e=>h e.val e.property,fun h e he=>h ⟨e,he⟩⟩
  rw [he]
  refine MeasurableSet.iInter fun e=>MeasurableSet.iInter fun i=>?_ 
  have hE : Measurable (singleEval (A:=A) e.val i) := by
    change Measurable (fun x=>FreeGroup.lift (fun j=>singleAssign i x j) e.val.2)
    refine evalWord_measurable hM hI (fun j x=>singleAssign i x j) ?_ _
    intro j
    by_cases h : j=i
    · subst j
      have he : (fun x : A=>singleAssign i x i)=id := funext fun x=>ite_eq_left rfl
      rw [he]
      exact measurable_id
    · simpa only [singleAssign,ite_eq_right h] using (measurable_const : Measurable (fun _ : A=>(1:A)))
  exact hE (measurableSet_singleton 1)

abbrev BorelAbelianBase := Multiplicative FixedAmbient

instance : MeasurableSpace BorelAbelianBase := inferInstanceAs (MeasurableSpace FixedAmbient)
instance : StandardBorelSpace BorelAbelianBase := baddFixedAmbient.std

theorem borelAbelianBase_mul : Measurable (fun p : BorelAbelianBase×BorelAbelianBase=>p.1*p.2) :=
  baddFixedAmbient.add
theorem borelAbelianBase_inv : Measurable (fun a : BorelAbelianBase=>a⁻¹) := baddFixedAmbient.neg

abbrev BorelAbelianDonor (T : Set Law) := abelianLawPart T BorelAbelianBase

theorem borelAbelianDonor_standardBorel (T : Set Law) : StandardBorelSpace (BorelAbelianDonor T) :=
  (measurable_abelianLawPart borelAbelianBase_mul borelAbelianBase_inv T).standardBorel

theorem borelAbelianDonor_mul (T : Set Law) :
    Measurable (fun p : BorelAbelianDonor T×BorelAbelianDonor T=>p.1*p.2) :=
  (borelAbelianBase_mul.comp ((measurable_subtype_coe.comp measurable_fst).prodMk
    (measurable_subtype_coe.comp measurable_snd))).subtype_mk

theorem borelAbelianDonor_inv (T : Set Law) :
    Measurable (fun p : BorelAbelianDonor T=>p⁻¹) :=
  (borelAbelianBase_inv.comp measurable_subtype_coe).subtype_mk

omit [MeasurableSpace A] in
theorem borelAbelianDonor_receives (T : Set Law) (hSize : Cardinal.mk A≤Cardinal.continuum)
    (hT : Models T A) : ∃ f : A→*BorelAbelianDonor T,Function.Injective f := by
  obtain ⟨f,hf⟩ := fixedAmbient_embedding (Additive A) hSize
  let f' := f.toMultiplicative
  exact ⟨f'.codRestrict _ (fun x=>abelianLawPart_contains_model T hT f' ⟨x,rfl⟩),
    fun _ _ he=>hf (congrArg Subtype.val he)⟩

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.borelAbelianDonor_standardBorel
#print axioms InvariantsUniversality.Deletion.EquationalGroups.borelAbelianDonor_receives

@[expose] public section
namespace InvariantsUniversality.Deletion.BorelWordTests
open Cardinal InvariantsUniversality.KunenBorel IU.Root.Packing
open scoped Cardinal Classical
noncomputable section
open Classical

def finiteCantorTensor (R : Set (Cantor×Cantor)) : (n : ℕ)→(Fin (n+1)→Cantor)→Cantor
  | 0, x=>x 0
  | n+1, x=>realDecoder R (finiteCantorTensor R n (Fin.init x)) (x (Fin.last (n+1)))

theorem finiteCantorTensor_measurable (R : Set (Cantor×Cantor)) (hR : MeasurableSet R) (n : ℕ) :
    Measurable (finiteCantorTensor R n) := by
  induction n with
  | zero => exact measurable_pi_apply 0
  | succ n ih =>
    exact (realDecoder_measurable R hR).comp
      ((ih.comp (Measurable.of_eval fun i=>measurable_pi_apply i.castSucc)).prodMk
        (measurable_pi_apply (Fin.last (n+1))))

theorem cantor_separate_factors {R : Set (Cantor×Cantor)} (h : Decoder Cantor R)
    {A B : Type} (e : A↪Cantor) (f : B↪Cantor) (g : A×B→Cantor) :
    ∃ a : A→Cantor,∃ b : B→Cantor,∀ x y,realDecoder R (a x) (b y)=g (x,y) := by
  let G (p : Cantor×Cantor) : Cantor :=
    if H : p.1∈Set.range e ∧ p.2∈Set.range f then
      g (Classical.choose H.1,Classical.choose H.2)
    else fun _=>false
  have hG (x : A) (y : B) : G (e x,f y)=g (x,y) := by
    have hx : e x∈Set.range e := ⟨x,rfl⟩
    have hy : f y∈Set.range f := ⟨y,rfl⟩
    unfold G
    rw [dite_eq_left (show (e x,f y).1∈Set.range e ∧ (e x,f y).2∈Set.range f from ⟨hx,hy⟩)]
    exact congrArg g (Prod.ext (e.injective (Classical.choose_spec hx)) (f.injective (Classical.choose_spec hy)))
  obtain ⟨u,hu⟩ := realDecoder_factors h G
  exact ⟨u ∘ e,u ∘ f,fun x y=>(hu (e x) (f y)).trans (hG x y)⟩

theorem finiteCantorTensor_factors {R : Set (Cantor×Cantor)} (h : Decoder Cantor R)
    {A : Type} (hA : Cardinal.mk A≤Cardinal.continuum) :
    ∀ n : ℕ,∀ g : (Fin (n+1)→A)→Cantor,
      ∃ l : Fin (n+1)→A→Cantor,∀ x,finiteCantorTensor R n (fun i=>l i (x i))=g x := by
  have hC : Cardinal.mk A≤Cardinal.mk Cantor := cantor_cardinal.symm ▸ hA
  let eA : A↪Cantor := (Cardinal.le_def _ _).mp hC |>.some
  intro n
  induction n with
  | zero =>
    intro g
    refine ⟨fun _ a=>g (fun _=>a),fun x=>?_⟩
    change g (fun _=>x 0)=g x
    congr 1
    funext i
    exact congrArg x (Fin.ext (by have h := i.isLt; omega : 0=i.val))
  | succ n ih =>
    intro g
    have hP : Cardinal.mk (Fin (n+1)→A)≤Cardinal.mk Cantor := by
      rw [Cardinal.mk_arrow,Cardinal.lift_uzero,Cardinal.mk_fin,Cardinal.lift_natCast]
      exact (Cardinal.power_le_power_right hC).trans (Cardinal.power_nat_le
        (cantor_cardinal.symm ▸ Cardinal.aleph0_le_continuum))
    let eP : (Fin (n+1)→A)↪Cantor := (Cardinal.le_def _ _).mp hP |>.some
    obtain ⟨a,b,hg⟩ := cantor_separate_factors h eP eA (fun z=>g (Fin.snoc z.1 z.2))
    obtain ⟨l,hl⟩ := ih a
    let L : Fin (n+2)→A→Cantor := Fin.snoc (α:=fun _=>A→Cantor) l b
    refine ⟨L,?_⟩
    intro x
    change realDecoder R (finiteCantorTensor R n (fun i=>(Fin.snoc (α:=fun _=>A→Cantor) l b i.castSucc) (x i.castSucc)))
      ((Fin.snoc (α:=fun _=>A→Cantor) l b (Fin.last (n+1))) (x (Fin.last (n+1))))=_
    simp only [Fin.snoc_castSucc,Fin.snoc_last]
    have hh : (fun i : Fin (n+1)=>l i (x i.castSucc))=(fun i=>l i (Fin.init x i)) := rfl
    rw [hh,hl (Fin.init x),hg,Fin.snoc_init_self]

end
end InvariantsUniversality.Deletion.BorelWordTests

#print axioms InvariantsUniversality.Deletion.BorelWordTests.finiteCantorTensor_factors
#print axioms InvariantsUniversality.Deletion.BorelWordTests.finiteCantorTensor_measurable

@[expose] public section
namespace InvariantsUniversality.Deletion.BorelWordTests
open scoped Classical
universe u v w
noncomputable section
open Classical

variable {A : Type u} {D : Type v} [Group A] [Group D]

theorem extends_lift_iff {I : Type*} (a : I→A) (d : I→D) (ha : Function.Surjective (FreeGroup.lift a)) :
    (∃ φ : A→*D,∀ i,φ (a i)=d i) ↔ ∀ w : FreeGroup I,FreeGroup.lift a w=1 → FreeGroup.lift d w=1 := by
  constructor
  · rintro ⟨f,hf⟩ w hw
    have he : f.comp (FreeGroup.lift a)=FreeGroup.lift d := by
      apply FreeGroup.ext_hom
      intro i
      simpa only [MonoidHom.comp_apply,FreeGroup.lift_apply_of] using hf i
    have h := congrArg (fun g : FreeGroup I→*D=>g w) he
    change f (FreeGroup.lift a w)=_ at h
    simpa only [hw,map_one] using h.symm
  · intro h
    let f := FreeGroup.lift a
    let g := FreeGroup.lift d
    have hk : f.ker≤g.ker := fun _ hw=>h _ hw
    let φ := (QuotientGroup.lift f.ker g hk).comp (QuotientGroup.quotientKerEquivOfSurjective f ha).symm.toMonoidHom
    have hComp : φ.comp f=g := by
      apply MonoidHom.ext
      intro w
      have he : (QuotientGroup.quotientKerEquivOfSurjective f ha).symm (f w)=QuotientGroup.mk' f.ker w := by
        apply (QuotientGroup.quotientKerEquivOfSurjective f ha).injective
        rw [MulEquiv.apply_symm_apply]
        rfl
      change (QuotientGroup.lift f.ker g hk) ((QuotientGroup.quotientKerEquivOfSurjective f ha).symm (f w))=g w
      rw [he]
      rfl
    refine ⟨φ,fun i=>?_⟩
    have hi := congrArg (fun t : FreeGroup I→*D=>t (FreeGroup.of i)) hComp
    simpa only [MonoidHom.comp_apply, f,g,FreeGroup.lift_apply_of] using hi

variable {X : Type w} [MeasurableSpace X] [MeasurableSpace D] [MeasurableSingletonClass D]

/-- The consistency guard is an actual countable intersection over all signed group words. -/
theorem consistent_score_measurable {I : Type*} (p : X→FreeGroup I→Prop)
    (hp : ∀ w,MeasurableSet {x | p x w}) (d : I→X→D) (hd : ∀ i,Measurable (d i))
    (hm : Measurable (fun x : D×D=>x.1*x.2)) (hi : Measurable (fun x : D=>x⁻¹))
    [Countable (FreeGroup I)] :
    MeasurableSet {x : X | ∀ w,p x w → FreeGroup.lift (fun i=>d i x) w=1} := by
  have he : {x : X | ∀ w,p x w → FreeGroup.lift (fun i=>d i x) w=1}=
      ⋂ w : FreeGroup I, {x | p x w}ᶜ ∪ {x | FreeGroup.lift (fun i=>d i x) w=1} := by
    ext x
    simp only [Set.mem_iInter,Set.mem_ofPred_eq,Set.mem_union,Set.mem_compl_iff,imp_iff_not_or]
  rw [he]
  apply MeasurableSet.iInter
  intro w
  exact (hp w).compl.union
    ((EquationalGroups.evalWord_measurable hm hi d hd w) (measurableSet_singleton 1))

omit [MeasurableSingletonClass D] in
theorem repaired_value_measurable {p : X→Prop} (hp : MeasurableSet {x | p x})
    (d : X→D) (hd : Measurable d) : Measurable (fun x=>if p x then d x else 1) :=
  Measurable.ite hp hd measurable_const

def firstCorrectedValue (ok : X→ℕ→Prop) (values : ℕ→X→D) (x : X) : D :=
  values (leastHit ok x) x

omit [Group D] [MeasurableSingletonClass D] in
theorem firstCorrectedValue_measurable (ok : X→ℕ→Prop) (values : ℕ→X→D)
    (h : ∀ n,MeasurableSet {x | ok x n}) (hV : ∀ n,Measurable (values n)) :
    Measurable (firstCorrectedValue ok values) :=
  measurable_evaluate_countable _ (leastHit_measurable ok h) values hV (fun _=>rfl)

omit [Group D] [MeasurableSpace X] [MeasurableSpace D] [MeasurableSingletonClass D] in
theorem firstCorrectedValue_reads (ok : X→ℕ→Prop) (values : ℕ→X→D) (x : X)
    (h : ∃ n,ok x n) (a : D) (hV : ∀ i,ok x i → values i x=a) :
    firstCorrectedValue ok values x=a :=
  hV _ (leastHit_mem ok x h)

end
end InvariantsUniversality.Deletion.BorelWordTests

#print axioms InvariantsUniversality.Deletion.BorelWordTests.extends_lift_iff
#print axioms InvariantsUniversality.Deletion.BorelWordTests.consistent_score_measurable

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open Cardinal InvariantsUniversality.KunenBorel
open scoped Cardinal Classical
noncomputable section
open Classical

variable (T : Set Law)

scoped instance (m : ℕ) : MeasurableSpace (RelativelyFree T (Fin m)) := ⊤
scoped instance (m : ℕ) : DiscreteMeasurableSpace (RelativelyFree T (Fin m)) :=
  inferInstanceAs (@DiscreteMeasurableSpace _ ⊤)

scoped instance (m : ℕ) : StandardBorelSpace (RelativelyFree T (Fin m)) :=
  let _ := finite_relativelyFree_countable T m
  inferInstance

structure CantorReadBack (Y : Type) [MeasurableSpace Y] where
  encode : Y→Cantor
  decode : Cantor→Y
  decode_measurable : Measurable decode
  reads : Function.LeftInverse decode encode

def standardBorelReadBack (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] : CantorReadBack Y := by
  let _ := upgradeStandardBorel (Y×Cantor)
  have hnc : ¬Countable (Y×Cantor) := fun h=>cantor_uncountable
    ((show Function.Injective (fun x : Cantor=>(Classical.choice (inferInstance : Nonempty Y),x)) from
      fun _ _ eq=>congrArg Prod.snd eq).countable)
  let e : (Y×Cantor)≃ᵐ Cantor := PolishSpace.measurableEquivNatBoolOfNotCountable hnc
  exact ⟨fun y=>e (y,fun _=>false),fun x=>(e.symm x).1,e.symm.measurable.fst,
    fun y=>congrArg Prod.fst (e.symm_apply_apply (y,fun _=>false))⟩

variable {Y : Type} [Monoid Y] [MeasurableSpace Y]

abbrev PaddedList (Y : Type) := ℕ × (ℕ→Y)

def encodeFinite (L : List Y) : PaddedList Y := (L.length,fun i=>L.getD i 1)
def decodeFinite (h : PaddedList Y) : List Y := List.ofFn fun i : Fin h.1=>h.2 i.val

omit [MeasurableSpace Y] in
theorem decodeFinite_reads (L : List Y) : decodeFinite (encodeFinite L)=L := by
  change List.ofFn (fun i : Fin L.length=>L.getD i.val 1)=L
  have he : (fun i : Fin L.length=>L.getD i.val 1)=L.get := by
    funext i
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt]
    rfl
  rw [he,List.ofFn_get]

omit [Monoid Y] [MeasurableSpace Y] in
theorem decodeFinite_length (c : PaddedList Y) : (decodeFinite c).length=c.1 :=
  List.length_ofFn

omit [MeasurableSpace Y] in
theorem decodeFinite_getD (c : PaddedList Y) (k : ℕ) :
    (decodeFinite c).getD k 1=if k<c.1 then c.2 k else 1 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : k<c.1
  · have hp : k<(decodeFinite c).length := by rwa [decodeFinite_length]
    rw [List.getElem?_eq_getElem hp,ite_eq_left h]
    exact List.getElem_ofFn (f:=fun i : Fin c.1=>c.2 i.val) _
  · have hp : ¬ k<(decodeFinite c).length := by rwa [decodeFinite_length]
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hp),ite_eq_right h]
    rfl

theorem decodeFinite_getD_measurable (k : ℕ) :
    Measurable (fun p : PaddedList Y=>(decodeFinite p).getD k 1) := by
  have hm : MeasurableSet {p : PaddedList Y | k<p.1} :=
    measurable_fst (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | k<n})
  simp only [decodeFinite_getD]
  exact Measurable.ite hm ((measurable_pi_apply k).comp measurable_snd) measurable_const

variable (D : Type) [CommGroup D] [MeasurableSpace D] [StandardBorelSpace D]

def rowCantorReadBack (k : ℕ) : CantorReadBack (PaddedList (RelativelyFree T (Fin k)×D)) :=
  standardBorelReadBack _

def encodeBorelRow (k : ℕ) (L : RowPayload T D k) : Cantor := (rowCantorReadBack T D k).encode (encodeFinite L)

def decodeBorelRow (k : ℕ) (x : Cantor) : RowPayload T D k :=
  decodeFinite ((rowCantorReadBack T D k).decode x)

theorem decodeBorelRow_reads (k : ℕ) (L : RowPayload T D k) :
    decodeBorelRow T D k (encodeBorelRow T D k L)=L := by
  unfold decodeBorelRow encodeBorelRow
  rw [(rowCantorReadBack T D k).reads,decodeFinite_reads]

theorem decodeBorelRow_length_measurable (k : ℕ) :
    Measurable (fun x : Cantor=>(decodeBorelRow T D k x).length) := by
  simp only [decodeBorelRow,decodeFinite_length]
  exact (rowCantorReadBack T D k).decode_measurable.fst

theorem decodeBorelRow_getD_measurable (k j : ℕ) :
    Measurable (fun x : Cantor=>(decodeBorelRow T D k x).getD j (1,1)) :=
  (decodeFinite_getD_measurable j).comp (rowCantorReadBack T D k).decode_measurable

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.decodeBorelRow_reads
#print axioms InvariantsUniversality.Deletion.EquationalGroups.decodeBorelRow_getD_measurable

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open Cardinal InvariantsUniversality.KunenBorel BorelWordTests Coordinates LevelDivision.Code InvariantsUniversality.LevelDivision
open scoped Cardinal Coordinates LevelDivision.Code LevelDivision Classical
noncomputable section
open Classical

abbrev BorelTableLabel := CantorLex ×ₗ CantorLex

def labelEq : BorelTableLabel ≃ (CantorLex×CantorLex) :=
  ⟨ofLex,toLex,fun _=>rfl,fun _=>rfl⟩

instance : MeasurableSpace BorelTableLabel :=
  MeasurableSpace.comap labelEq inferInstance

theorem cantorLex_std : StandardBorelSpace CantorLex :=
  measuredModelOfEquiv (⟨ofLex,toLex,fun _=>rfl,fun _=>rfl⟩ : CantorLex≃Cantor)

instance : StandardBorelSpace BorelTableLabel :=
  let _ := cantorLex_std
  measuredModelOfEquiv labelEq

theorem labelEq_measurable : Measurable labelEq := comap_measurable _

theorem borelTableLabel_order : MeasurableSet {x : BorelTableLabel×BorelTableLabel | x.1<x.2} := by
  let _ := cantorLex_std
  have h₁ : Measurable (fun x : BorelTableLabel×BorelTableLabel =>(labelEq x.1).1) :=
    labelEq_measurable.fst.comp measurable_fst
  have h₂ : Measurable (fun x : BorelTableLabel×BorelTableLabel =>(labelEq x.2).1) :=
    labelEq_measurable.fst.comp measurable_snd
  have h₃ : Measurable (fun x : BorelTableLabel×BorelTableLabel =>(labelEq x.1).2) :=
    labelEq_measurable.snd.comp measurable_fst
  have h₄ : Measurable (fun x : BorelTableLabel×BorelTableLabel =>(labelEq x.2).2) :=
    labelEq_measurable.snd.comp measurable_snd
  have he : {x : BorelTableLabel×BorelTableLabel | x.1<x.2}=
      {x | (labelEq x.1).1<(labelEq x.2).1} ∪
        ({x | (labelEq x.1).1=(labelEq x.2).1}∩{x | (labelEq x.1).2<(labelEq x.2).2}) := by
    ext x
    exact Prod.Lex.toLex_lt_toLex
  rw [he]
  exact ((h₁.prodMk h₂) cantorLex_measurable_lt).union
    ((measurableSet_eq_fun h₁ h₂).inter ((h₃.prodMk h₄) cantorLex_measurable_lt))

variable (T : Set Law) (D : Type) [CommGroup D] [MeasurableSpace D] [StandardBorelSpace D]
variable (R : Set (Cantor×Cantor)) {n : ℕ}

def labelDecoder (k j : ℕ) (x : BorelTableLabel) : Cantor :=
  cantorRow (ofLex (labelEq x).2) (Nat.pair k j)

theorem labelDecoder_measurable (k j : ℕ) : Measurable (labelDecoder k j) :=
  (cantorRow_measurable (Nat.pair k j)).comp ((comap_measurable ofLex).comp labelEq_measurable.snd)

def borelFixedRows (k : Fin (n+1)) (xs : Fin (k.val+1)→BorelTableLabel) :
    PayloadPalette T D (n+1) :=
  let L := decodeBorelRow T D (k.val+1) (finiteCantorTensor R k.val (fun i=>labelDecoder k.val i.val (xs i)))
  fun j=>if h : k=j then h ▸ L else []

theorem borelFixedRows_diag (k : Fin (n+1)) (xs : Fin (k.val+1)→BorelTableLabel) :
    borelFixedRows T D R k xs k=
      decodeBorelRow T D (k.val+1) (finiteCantorTensor R k.val (fun i=>labelDecoder k.val i.val (xs i))) := by
  simp [borelFixedRows]

theorem borelFixedRows_diagonal_bits (hR : MeasurableSet R) :
    BorelRowWords T (borelFixedRows (n:=n) T D R) := by
  have hM (k : Fin (n+1)) : Measurable (fun xs : Fin (k.val+1)→BorelTableLabel=>
      finiteCantorTensor R k.val (fun i=>labelDecoder k.val i.val (xs i))) :=
    (finiteCantorTensor_measurable R hR k.val).comp
      (Measurable.of_eval fun i=>(labelDecoder_measurable k.val i.val).comp (measurable_pi_apply i))
  refine ⟨?_,?_⟩
  · intro k j
    simp only [borelFixedRows_diag]
    exact ((decodeBorelRow_length_measurable T D _).comp (hM k))
      (MeasurableSet.of_discrete : MeasurableSet {x : ℕ | j<x})
  · intro k j w
    simp only [borelFixedRows_diag]
    exact (((decodeBorelRow_getD_measurable T D _ j).comp (hM k)).fst)
      (measurableSet_singleton w)

theorem borelFixedRows_diagonal_values (hR : MeasurableSet R) (k : Fin (n+1)) (j : ℕ) :
    Measurable (fun xs : Fin (k.val+1)→BorelTableLabel=>((borelFixedRows T D R k xs k).getD j (1,1)).2) := by
  have hM : Measurable (fun xs : Fin (k.val+1)→BorelTableLabel=>
      finiteCantorTensor R k.val (fun i=>labelDecoder k.val i.val (xs i))) :=
    (finiteCantorTensor_measurable R hR k.val).comp
      (Measurable.of_eval fun i=>(labelDecoder_measurable k.val i.val).comp (measurable_pi_apply i))
  simp only [borelFixedRows_diag]
  exact ((decodeBorelRow_getD_measurable T D _ j).comp hM).snd

theorem borelFixedRows_realizes_all (hR : Decoder Cantor R)
    {I : Type} [LinearOrder I] (hI : Cardinal.mk I≤Cardinal.continuum)
    (tag : I↪o CantorLex)
    (rows : ∀ k : Fin (n+1),(Fin (k.val+1)→I)→RowPayload T D (k.val+1)) :
    ∃ e : I↪o BorelTableLabel,∀ k xs,borelFixedRows T D R k (fun i=>e (xs i)) k=rows k xs := by
  have hTable (k : Fin (n+1)) := finiteCantorTensor_factors hR hI k.val
    (fun x=>encodeBorelRow T D (k.val+1) (rows k x))
  choose l hl using hTable
  let keyAt (x : I) (z : ℕ×ℕ) : Cantor :=
    if h : z.1<n+1 then
      let k : Fin (n+1) := ⟨z.1,h⟩
      if hj : z.2<k.val+1 then l k ⟨z.2,hj⟩ x else fun _=>false
    else fun _=>false
  let keys (x : I) : Cantor := cantorJoin (fun z=>keyAt x (Nat.unpair z))
  let e : I↪o BorelTableLabel :=
    OrderEmbedding.ofStrictMono (fun x=>toLex (tag x,toLex (keys x)))
      (fun _ _ h=>Prod.Lex.toLex_lt_toLex.mpr (Or.inl (tag.strictMono h)))
  refine ⟨e,fun k xs=>?_⟩
  rw [borelFixedRows_diag]
  have he (i : Fin (k.val+1)) : labelDecoder k.val i.val (e (xs i))=l k i (xs i) := by
    change cantorRow (keys (xs i)) (Nat.pair k.val i.val)=_
    change cantorRow (cantorJoin (fun z=>keyAt (xs i) (Nat.unpair z))) (Nat.pair k.val i.val)=_
    rw [cantorRow_join,Nat.unpair_pair]
    unfold keyAt
    rw [dite_eq_left k.isLt,dite_eq_left i.isLt]
  rw [show (fun i=>labelDecoder k.val i.val (e (xs i)))=fun i=>l k i (xs i) from funext he,hl]
  exact decodeBorelRow_reads T D _ _

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.borelFixedRows_diagonal_bits
#print axioms InvariantsUniversality.Deletion.EquationalGroups.borelFixedRows_realizes_all

@[expose] public section
namespace InvariantsUniversality.Deletion.BorelWordTests
open scoped Classical
universe u v w
noncomputable section
open Classical

variable {A : Type u} {G : Type v} {V : Type w} [Monoid A] [Monoid G] [Monoid V]

def goodRows (f : A→G) (legal : G→Prop) (L : List (A×V)) : List (G×V) :=
  (L.map (fun z=>(f z.1,z.2))).filter (fun z=>decide (legal z.1))

def completeGoodRows (f : A→G) (legal : G→Prop) (L : List (A×V)) (M : List G) : List (G×V) :=
  let g := goodRows f legal L
  g++(M.filter (fun w=>decide (w∉g.map Prod.fst))).map (fun w=>(w,1))

def rawRowSlot (f : A→G) (legal : G→Prop) (L : List (A×V)) (k : ℕ) : G×V :=
  let z := L.getD k (1,1)
  if k<L.length ∧ legal (f z.1) then (f z.1,z.2) else (1,1)

def completeRowSlot (f : A→G) (legal : G→Prop) (L : List (A×V)) (M : List G) : ℕ⊕ℕ→G×V
  | .inl j => rawRowSlot f legal L j
  | .inr j => if h : j<M.length then
      let w := M[j]
      if w∈(goodRows f legal L).map Prod.fst then (1,1) else (w,1)
    else (1,1)

omit [Monoid G] in
theorem goodRows_getD_iff (f : A→G) (legal : G→Prop) (L : List (A×V)) (z : G×V) :
    z∈goodRows f legal L ↔
      ∃ j : ℕ, j<L.length ∧ legal (f (L.getD j (1,1)).1) ∧
        (f (L.getD j (1,1)).1,(L.getD j (1,1)).2)=z := by
  constructor
  · intro h
    have hz := of_decide_eq_true (List.mem_filter.mp h).2
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hu
    refine ⟨j,hj,?_,?_⟩
    · simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some] using hz
    · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
      rfl
  · rintro ⟨j,hj,hLeg,rfl⟩
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨L.getD j (1,1),?_,rfl⟩,decide_eq_true hLeg⟩
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
    exact List.getElem_mem hj

theorem completeRowSlot_cases (f : A→G) (legal : G→Prop) (L : List (A×V)) (M : List G)
    (k : ℕ⊕ℕ) : completeRowSlot f legal L M k=(1,1) ∨
      completeRowSlot f legal L M k∈completeGoodRows f legal L M := by
  cases k with
  | inl j =>
    change rawRowSlot f legal L j=(1,1) ∨ _
    by_cases h : j<L.length ∧ legal (f (L.getD j (1,1)).1)
    · have he : completeRowSlot f legal L M (.inl j)=(f (L.getD j (1,1)).1,(L.getD j (1,1)).2) := by
        change rawRowSlot f legal L j=_
        rw [rawRowSlot,ite_eq_left h]
      apply Or.inr
      rw [he]
      exact List.mem_append_left _ ((goodRows_getD_iff f legal L _).mpr ⟨j,h.1,h.2,rfl⟩)
    · exact Or.inl (by rw [rawRowSlot,ite_eq_right h])
  | inr j =>
    by_cases h : j<M.length
    · by_cases he : M[j]∈(goodRows f legal L).map Prod.fst
      · exact Or.inl (by simp only [completeRowSlot,dite_eq_left h,ite_eq_left he])
      · refine Or.inr ?_
        simp only [completeRowSlot,dite_eq_left h,ite_eq_right he,completeGoodRows]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨M[j],
          List.mem_filter.mpr ⟨List.getElem_mem h,decide_eq_true he⟩,rfl⟩)
    · exact Or.inl (by rw [completeRowSlot,dite_eq_right h])

theorem completeRowSlot_hits (f : A→G) (legal : G→Prop) (L : List (A×V)) (M : List G)
    (z : G×V) (hz : z∈completeGoodRows f legal L M) :
    ∃ k,completeRowSlot f legal L M k=z := by
  rcases List.mem_append.mp hz with hz|hz
  · obtain ⟨j,hj,hl,he⟩ := (goodRows_getD_iff f legal L z).mp hz
    refine ⟨.inl j,?_⟩
    change rawRowSlot f legal L j=z
    rw [rawRowSlot,ite_eq_left ⟨hj,hl⟩,he]
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    have hN := of_decide_eq_true (List.mem_filter.mp hw).2
    obtain ⟨j,hj,hEq⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp hw).1
    refine ⟨.inr j,?_⟩
    rw [completeRowSlot,dite_eq_left hj,hEq,ite_eq_right hN]

variable {X : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace G] [MeasurableSpace V]
variable [Countable G] [MeasurableSingletonClass G]

omit [MeasurableSpace V] [Countable G] [Monoid G] in
theorem goodRows_hasWord_measurable
    (f : A→G) (hf : Measurable f) (legal : G→Prop) (hlegal : MeasurableSet {w | legal w})
    (L : X→List (A×V)) (hLength : Measurable fun x=>(L x).length)
    (hRow : ∀ j,Measurable fun x=>((L x).getD j (1,1)).1) (w : G) :
    MeasurableSet {x | w∈(goodRows f legal (L x)).map Prod.fst} := by
  have he : {x | w∈(goodRows f legal (L x)).map Prod.fst}=
      ⋃ j : ℕ, ({x | j<(L x).length}∩{x | legal (f ((L x).getD j (1,1)).1)}) ∩
        {x | f ((L x).getD j (1,1)).1=w} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff]
    constructor
    · intro h
      obtain ⟨z,hz,he⟩ := List.mem_map.mp h
      obtain ⟨j,hj,hLeg,hEq⟩ := (goodRows_getD_iff f legal (L x) z).mp hz
      exact ⟨j,⟨hj,hLeg⟩,(congrArg Prod.fst hEq).trans he⟩
    · rintro ⟨j,⟨hj,hLeg⟩,hEq⟩
      exact List.mem_map.mpr ⟨_,(goodRows_getD_iff f legal (L x) _).mpr ⟨j,hj,hLeg,rfl⟩,hEq⟩
  rw [he]
  refine MeasurableSet.iUnion fun j=>?_ 
  exact ((hLength (MeasurableSet.of_discrete : MeasurableSet {r : ℕ | j<r})).inter ((hf.comp (hRow j)) hlegal)).inter
    ((hf.comp (hRow j)) (measurableSet_singleton w))

omit [Countable G] in
theorem completeRowSlot_measurable
    (f : A→G) (hf : Measurable f) (legal : G→Prop) (hlegal : MeasurableSet {w | legal w})
    (L : X→List (A×V)) (hLength : Measurable fun x=>(L x).length)
    (hRow : ∀ j,Measurable fun x=>(L x).getD j (1,1)) (M : List G) (k : ℕ⊕ℕ) :
    Measurable (fun x=>completeRowSlot f legal (L x) M k) := by
  cases k with
  | inl j =>
    have h : MeasurableSet {x | j<(L x).length ∧ legal (f ((L x).getD j (1,1)).1)} :=
      (hLength (MeasurableSet.of_discrete : MeasurableSet {r : ℕ | j<r})).inter
        ((hf.comp (hRow j).fst) hlegal)
    exact Measurable.ite h ((hf.comp (hRow j).fst).prodMk (hRow j).snd) measurable_const
  | inr j =>
    by_cases h : j<M.length
    · simp only [completeRowSlot,dite_eq_left h]
      exact Measurable.ite (goodRows_hasWord_measurable f hf legal hlegal L hLength
        (fun j=>(hRow j).fst) M[j]) measurable_const measurable_const
    · simpa only [completeRowSlot,dite_eq_right h] using (measurable_const : Measurable (fun _ : X=>(1,1) : X→G×V))

end
end InvariantsUniversality.Deletion.BorelWordTests

#print axioms InvariantsUniversality.Deletion.BorelWordTests.completeRowSlot_hits
#print axioms InvariantsUniversality.Deletion.BorelWordTests.completeRowSlot_measurable

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open scoped Classical
open BorelWordTests
noncomputable section
open Classical

variable (T : Set Law) {J V : Type} [MeasurableSpace J] [MeasurableSpace V] [CommGroup V] {n : ℕ}
variable (read : ∀ k : Fin (n+1),(Fin (k.val+1)→J)→PayloadPalette T V (n+1))

def borelLocalSlot {r : ℕ} (x : Fin r→J) (U : Finset (Fin r)) (i : ℕ⊕ℕ) :
    RelativelyFree T (Fin r)×V :=
  if h : 0<U.card ∧ U.card≤n+1 then
    let k := supportArity U h
    let s := sortedSupport U h
    completeRowSlot (relFreeIncluded T s.toEmbedding)
      (fun w=>w∈(freeDeletable T (Fin r)).finiteCuts.brunnian U)
      (read k (x ∘ s) k) ((freeDeletable T (Fin r)).mandatoryWords n U).toList i
  else (1,1)

omit [MeasurableSpace J] [MeasurableSpace V] in
theorem completedRows_local_unfold {r : ℕ} (x : Fin r→J) (U : Finset (Fin r))
    (h : 0<U.card ∧ U.card≤n+1) :
    completedRows T (localReadFor T read x) U=
      completeGoodRows (relFreeIncluded T (sortedSupport U h).toEmbedding)
        (fun w=>w∈(freeDeletable T (Fin r)).finiteCuts.brunnian U)
        (read (supportArity U h) (x ∘ sortedSupport U h) (supportArity U h))
        ((freeDeletable T (Fin r)).mandatoryWords n U).toList := by
  simp only [completedRows,dite_eq_left h,decodedRows,localReadFor,completeGoodRows,goodRows]
  congr 1
  apply congrArg (List.map (fun w : RelativelyFree T (Fin r) => (w,(1 : V))))
  congr 1
  funext w
  exact (decide_eq_decide).2 Iff.rfl

omit [MeasurableSpace J] [MeasurableSpace V] in
theorem borelLocalSlot_cases {r : ℕ} (x : Fin r→J) (U : Finset (Fin r)) (i : ℕ⊕ℕ) :
    borelLocalSlot T read x U i=(1,1) ∨
      borelLocalSlot T read x U i∈completedRows T (localReadFor T read x) U := by
  by_cases h : 0<U.card ∧ U.card≤n+1
  · rw [borelLocalSlot,dite_eq_left h,completedRows_local_unfold T read x U h]
    let k := supportArity U h
    let e := (sortedSupport U h).toEmbedding
    exact completeRowSlot_cases (relFreeIncluded T e)
      (fun w=>w∈(freeDeletable T (Fin r)).finiteCuts.brunnian U)
      (read k (x ∘ e) k) ((freeDeletable T (Fin r)).mandatoryWords n U).toList i
  · exact Or.inl (by rw [borelLocalSlot,dite_eq_right h])

omit [MeasurableSpace J] [MeasurableSpace V] in
theorem borelLocalSlot_hits {r : ℕ} (x : Fin r→J) (U : Finset (Fin r))
    (z : RelativelyFree T (Fin r)×V) (hz : z∈completedRows T (localReadFor T read x) U) :
    ∃ i,borelLocalSlot T read x U i=z := by
  by_cases h : 0<U.card ∧ U.card≤n+1
  · simp only [borelLocalSlot,dite_eq_left h]
    rw [completedRows_local_unfold T read x U h] at hz
    let k := supportArity U h
    let e := (sortedSupport U h).toEmbedding
    exact completeRowSlot_hits (relFreeIncluded T e)
      (fun w=>w∈(freeDeletable T (Fin r)).finiteCuts.brunnian U)
      (read k (x ∘ e) k) ((freeDeletable T (Fin r)).mandatoryWords n U).toList z hz
  · rw [completedRows,dite_eq_right h] at hz
    exact (List.not_mem_nil hz).elim

theorem borelLocalSlot_measurable
    (hRead : BorelRowWords T read)
    (hValue : ∀ k : Fin (n+1),∀ j : ℕ,
      Measurable (fun x : Fin (k.val+1)→J=>(((read k x) k).getD j (1,1)).2))
    {r : ℕ} (U : Finset (Fin r)) (i : ℕ⊕ℕ) : Measurable (fun x=>borelLocalSlot T read x U i) := by
  by_cases h : 0<U.card ∧ U.card≤n+1
  · simp only [borelLocalSlot,dite_eq_left h]
    let k := supportArity U h
    let s := sortedSupport U h
    let L : (Fin r→J)→List (RelativelyFree T (Fin (k.val+1))×V) := fun x=>read k (x ∘ s) k
    have hf : Measurable (fun x : Fin r→J =>x ∘ s) := Measurable.of_eval fun _=>measurable_pi_apply _
    let _ := finite_relativelyFree_countable T r
    let _ := finite_relativelyFree_countable T (k.val+1)
    have hL : Measurable (fun x : Fin r→J=>(L x).length) := by
      apply measurable_by_countable_fibres
      intro m
      have he : {x : Fin r→J | (L x).length=m}=
          {x | m<(L x).length}ᶜ∩{x | m=0 ∨ m-1<(L x).length} := by
        ext x
        simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_compl_iff]
        omega
      rw [he]
      have hm : MeasurableSet {x : Fin r→J | m<(L x).length} := hf (hRead.index k m)
      apply hm.compl.inter
      by_cases hm0 : m=0
      · simp [hm0]
      · simp only [hm0,false_or]
        exact hf (hRead.index k (m-1))
    have hx (j : ℕ) : Measurable (fun x : Fin r→J=>(L x).getD j (1,1)) := by
      refine Measurable.prodMk ?_ ((hValue k j).comp hf)
      apply measurable_by_countable_fibres
      intro w
      exact hf (hRead.word k j w)
    exact completeRowSlot_measurable _ Measurable.of_discrete _ MeasurableSet.of_discrete L hL hx _ i
  · simpa only [borelLocalSlot,dite_eq_right h] using
      (measurable_const : Measurable (fun _ : Fin r→J=>(1,1) : (Fin r→J)→RelativelyFree T (Fin r)×V))

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.borelLocalSlot_measurable
#print axioms InvariantsUniversality.Deletion.EquationalGroups.borelLocalSlot_hits

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open scoped Classical
open BorelWordTests
noncomputable section
open Classical

variable (T : Set Law) {J V : Type} [LinearOrder J] [MeasurableSpace J] [MeasurableSpace V] [CommGroup V] {n : ℕ}
variable (read : ∀ k : Fin (n+1),(Fin (k.val+1)→J)→PayloadPalette T V (n+1))

abbrev RowIndex := ℕ⊕ℕ

def slotWord {r : ℕ} (x : Fin r→J) (U : Finset (Fin r)) (w : FreeGroup RowIndex) : RelativelyFree T (Fin r) :=
  FreeGroup.lift (fun i=>(borelLocalSlot T read x U i).1) w

def slotScore {r : ℕ} (x : Fin r→J) (U : Finset (Fin r)) (w : FreeGroup RowIndex) : V :=
  FreeGroup.lift (fun i=>(borelLocalSlot T read x U i).2) w

def localScoreConsistent {r : ℕ} (x : Fin r→J) (U : Finset (Fin r)) : Prop :=
  ∀ w : FreeGroup RowIndex,
    slotWord T read x U w∈kernelCommutator (decodedBank T (localReadFor T read x)).normalKernel →
      slotScore T read x U w=1

def localScoreRepair {r : ℕ} (x : Fin r→J) (U : Finset (Fin r)) (i : RowIndex) : V :=
  if localScoreConsistent T read x U then (borelLocalSlot T read x U i).2 else 1

variable (hRead : BorelRowWords T read)
variable (hValue : ∀ k : Fin (n+1),∀ j : ℕ,
      Measurable (fun x : Fin (k.val+1)→J=>(((read k x) k).getD j (1,1)).2))
variable (hM : Measurable (fun p : V×V=>p.1*p.2)) (hI : Measurable (fun x : V=>x⁻¹))

omit [LinearOrder J] in
include hRead hValue in
theorem slotWord_measurable {r : ℕ} (U : Finset (Fin r)) (w : FreeGroup RowIndex) :
    Measurable (fun x : Fin r→J=>slotWord T read x U w) := by
  let _ := finite_relativelyFree_countable T r
  exact evalWord_measurable Measurable.of_discrete Measurable.of_discrete _
    (fun i=>(borelLocalSlot_measurable T read hRead hValue U i).fst) w

omit [LinearOrder J] in
include hRead hValue hM hI in
theorem slotScore_measurable {r : ℕ} (U : Finset (Fin r)) (w : FreeGroup RowIndex) :
    Measurable (fun x : Fin r→J=>slotScore T read x U w) :=
  evalWord_measurable hM hI _ (fun i=>(borelLocalSlot_measurable T read hRead hValue U i).snd) w

omit [LinearOrder J] in
include hRead hValue hM hI in
theorem localScoreConsistent_measurable [MeasurableSingletonClass V] {r : ℕ} (U : Finset (Fin r)) :
    MeasurableSet {x : Fin r→J | localScoreConsistent T read x U} := by
  have hA : Countable RowIndex := inferInstance
  let _ : Countable (FreeGroup RowIndex) :=
    Cardinal.mk_le_aleph0_iff.mp (freeWord_card_le le_rfl (Cardinal.mk_le_aleph0_iff.mpr hA))
  let _ := finite_relativelyFree_countable T r
  have hK (w : FreeGroup RowIndex) : MeasurableSet {x : Fin r→J |
        slotWord T read x U w∈kernelCommutator (decodedBank T (localReadFor T read x)).normalKernel} := by
    have he : {x : Fin r→J |
        slotWord T read x U w∈kernelCommutator (decodedBank T (localReadFor T read x)).normalKernel}=
        ⋃ z : RelativelyFree T (Fin r), {x | slotWord T read x U w=z}∩
          {x | z∈kernelCommutator (decodedBank T (localReadFor T read x)).normalKernel} := by
      ext x
      simp only [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq]
      exact ⟨fun h=>⟨_,rfl,h⟩,fun ⟨z,he,hz⟩=>he.symm ▸ hz⟩
    rw [he]
    exact MeasurableSet.iUnion fun z=>
      ((slotWord_measurable T read hRead hValue U w) (measurableSet_singleton z)).inter
        (localCommutator_word_measurable T read hRead z)
  exact consistent_score_measurable _ hK (fun i x=>(borelLocalSlot T read x U i).2)
    (fun i=>(borelLocalSlot_measurable T read hRead hValue U i).snd) hM hI

omit [LinearOrder J] in
include hRead hValue hM hI in
theorem localScoreRepair_measurable [MeasurableSingletonClass V] {r : ℕ} (U : Finset (Fin r)) (i : RowIndex) :
    Measurable (fun x : Fin r→J=>localScoreRepair T read x U i) :=
  repaired_value_measurable (localScoreConsistent_measurable T read hRead hValue hM hI U)
    (fun x=>(borelLocalSlot T read x U i).2) (borelLocalSlot_measurable T read hRead hValue U i).snd

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.localScoreRepair_measurable

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open scoped Classical
open BorelWordTests
noncomputable section
open Classical

variable (T : Set Law) {J V : Type} [LinearOrder J] [CommGroup V] {n : ℕ}
variable (read : ∀ k : Fin (n+1),(Fin (k.val+1)→J)→PayloadPalette T V (n+1))
variable {r : ℕ} (x : Fin r↪o J) (U : Finset (Fin r))

local notation "B" => decodedBank T read
local notation "G" => freeDeletable T J
local notation "Uglobal" => U.map x.toEmbedding
local notation "inc" => relFreeIncluded T x.toEmbedding
abbrev slotModule := (freeDeletable T J).kernelLocalModule (K:=(decodedBank T read).normalKernel) (U.map x.toEmbedding)
local notation "M" => slotModule T read x U

theorem slot_globalRow_cases (i : RowIndex) :
    rowImage T x (borelLocalSlot T read x U i)=(1,1) ∨
      rowImage T x (borelLocalSlot T read x U i)∈completedRows T read Uglobal := by
  rcases borelLocalSlot_cases T read x U i with h|h
  · exact Or.inl (by rw [h]; exact Prod.ext (map_one _) rfl)
  · exact Or.inr ((completedRows_pullback T x read U _).mpr ⟨_,h,rfl⟩)

theorem slot_globalRow_hits (z : RelativelyFree T J×V) (hz : z∈completedRows T read Uglobal) :
    ∃ i,rowImage T x (borelLocalSlot T read x U i)=z := by
  obtain ⟨p,hp,he⟩ := (completedRows_pullback T x read U z).mp hz
  obtain ⟨i,hi⟩ := borelLocalSlot_hits T read x U p hp
  exact ⟨i,(congrArg (rowImage T x) hi).trans he⟩

theorem slot_globalRow_inKernel (i : RowIndex) :
    inc (borelLocalSlot T read x U i).1∈(B).normalKernel := by
  rcases slot_globalRow_cases T read x U i with h|h
  · rw [show inc (borelLocalSlot T read x U i).1=1 from congrArg Prod.fst h]
    exact (B).normalKernel.one_mem
  · exact (B).local_mem_kernel (S:=Uglobal)
      ⟨(borelLocalSlot T read x U i).2,h⟩

theorem slot_globalRow_inBrunnian (i : RowIndex) :
    inc (borelLocalSlot T read x U i).1∈(G).finiteCuts.brunnian Uglobal := by
  rcases slot_globalRow_cases T read x U i with h|h
  · rw [show inc (borelLocalSlot T read x U i).1=1 from congrArg Prod.fst h]
    exact ((G).finiteCuts.brunnian Uglobal).one_mem
  · exact completedRows_actual T read Uglobal _ h

def slotCenter (i : RowIndex) : Multiplicative M :=
  let w := inc (borelLocalSlot T read x U i).1
  let hK := slot_globalRow_inKernel T read x U i
  ⟨kernelElem (B).normalKernel w hK,
    ⟨⟨w,hK⟩,slot_globalRow_inBrunnian T read x U i,rfl⟩⟩

def slotCenterInclusion : Multiplicative M→*(B).CenterImage :=
  (M).subtype.toAddMonoidHom.toMultiplicative

theorem slotCenterInclusion_injective : Function.Injective (slotCenterInclusion T read x U) :=
  Subtype.val_injective

theorem slotCenterInclusion_range :
    (slotCenterInclusion T read x U).range=(G).localCentral (K:=(B).normalKernel) Uglobal := by
  ext v
  exact ⟨fun ⟨a,ha⟩=>ha ▸ a.property,fun h=>⟨⟨v,h⟩,rfl⟩⟩

theorem slotCenterLift_surj : Function.Surjective (FreeGroup.lift (slotCenter T read x U)) := by
  let a := slotCenter T read x U
  let f := slotCenterInclusion T read x U
  let h := f.comp (FreeGroup.lift a)
  have hMap : (B).namedAt Uglobal⊆h.range := by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨v,hv⟩ := hw
    obtain ⟨i,he⟩ := slot_globalRow_hits T read x U (w,v) hv
    refine ⟨FreeGroup.of i,?_⟩
    rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of]
    apply Subtype.ext
    exact congrArg (kernelAmbientMap (B).normalKernel) (congrArg Prod.fst he)
  have hRange : (G).localCentral (K:=(B).normalKernel) Uglobal≤h.range := by
    rw [(B).localCentral_eq_closure_namedAt Uglobal,Subgroup.closure_le]
    exact hMap
  intro v
  have hv : f v∈(G).localCentral (K:=(B).normalKernel) Uglobal := v.property
  obtain ⟨w,hw⟩ := hRange hv
  exact ⟨w,slotCenterInclusion_injective T read x U hw⟩

theorem slotCenter_word_eq_one_iff (w : FreeGroup RowIndex) :
    FreeGroup.lift (slotCenter T read x U) w=1 ↔
      slotWord T read x U w∈kernelCommutator (decodedBank T (localReadFor T read x)).normalKernel := by
  let f := ((kernelCentral (B).normalKernel).subtype).comp (slotCenterInclusion T read x U)
  have hf : Function.Injective f := Subtype.val_injective.comp (slotCenterInclusion_injective T read x U)
  have hWord : f.comp (FreeGroup.lift (slotCenter T read x U))=
      ((kernelAmbientMap (B).normalKernel).comp inc).comp
        (FreeGroup.lift (fun i=>(borelLocalSlot T read x U i).1)) := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply,FreeGroup.lift_apply_of]
    rfl
  have hRead := congrArg (fun g : FreeGroup RowIndex→*KernelAmbient (B).normalKernel=>g w) hWord
  change f (FreeGroup.lift (slotCenter T read x U) w)=
    kernelAmbientMap (B).normalKernel (inc (slotWord T read x U w)) at hRead
  rw [←hf.eq_iff, map_one, hRead]
  rw [show kernelAmbientMap (B).normalKernel (inc (slotWord T read x U w))=1 ↔
      inc (slotWord T read x U w)∈kernelCommutator (B).normalKernel from QuotientGroup.eq_one_iff _]
  rw [included_mem_actualCommutator_iff,projectedRows_pullback]
  rfl

theorem localScoreConsistent_iff_catalog :
    localScoreConsistent T read x U ↔
      ∃ f : Multiplicative M→*V,∀ i,f (slotCenter T read x U i)=(borelLocalSlot T read x U i).2 := by
  rw [extends_lift_iff _ _ (slotCenterLift_surj T read x U)]
  constructor
  · intro h w hw
    exact h w ((slotCenter_word_eq_one_iff T read x U w).mp hw)
  · intro h w hw
    exact h w ((slotCenter_word_eq_one_iff T read x U w).mpr hw)

def hasLocalAssignments (P : AdmittedSupport J (n+1)) : Prop :=
  ∃ f : (G).kernelLocalModule (K:=(B).normalKernel) P.val→+Additive V,
    ∀ z∈decodedAssignments T read P,f z.1=z.2

theorem localScoreConsistent_iff_assignments
    (hAd : 0<(Uglobal).card ∧ (Uglobal).card≤n+1) :
    localScoreConsistent T read x U ↔ hasLocalAssignments T read (⟨Uglobal,hAd⟩ : AdmittedSupport J (n+1)) := by
  rw [localScoreConsistent_iff_catalog,hasLocalAssignments]
  refine ⟨?_,?_⟩
  · rintro ⟨f,hf⟩
    refine ⟨f.toAdditive,?_⟩
    intro z hz
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hz
    obtain ⟨i,he⟩ := slot_globalRow_hits T read x U row.val row.property
    have hm : slotCenter T read x U i=(decodedRowInModule T read ⟨Uglobal,hAd⟩ row).1 := by
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (kernelAmbientMap (B).normalKernel) (congrArg Prod.fst he)
    exact (congrArg f hm).symm.trans ((hf i).trans (congrArg Prod.snd he))
  · rintro ⟨f,hf⟩
    refine ⟨f.toMultiplicative,?_⟩
    intro i
    rcases slot_globalRow_cases T read x U i with h|h
    · have ha : slotCenter T read x U i=1 := by
        apply Subtype.ext
        apply Subtype.ext
        change kernelAmbientMap (B).normalKernel (inc (borelLocalSlot T read x U i).1)=1
        exact (congrArg (kernelAmbientMap (B).normalKernel) (congrArg Prod.fst h)).trans (map_one _)
      rw [ha, show (borelLocalSlot T read x U i).2=1 from congrArg Prod.snd h]
      exact map_one (f.toMultiplicative)
    · let z : {z // z∈completedRows T read Uglobal} := ⟨rowImage T x (borelLocalSlot T read x U i),h⟩
      have hz : (decodedRowInModule T read ⟨Uglobal,hAd⟩ z)∈decodedAssignments T read ⟨Uglobal,hAd⟩ :=
        List.mem_map.mpr ⟨z,List.mem_attach _ _,rfl⟩
      exact hf _ hz

theorem localScoreRepair_literal (hc : centralLayer (RelativelyFree T J) (n+1)=⊥) (i : RowIndex) :
    decodedChosenValues T read hc (kernelElem (B).normalKernel (inc (borelLocalSlot T read x U i).1)
      (slot_globalRow_inKernel T read x U i))=localScoreRepair T read x U i := by
  rcases slot_globalRow_cases T read x U i with hs|hs
  · have he : kernelElem (B).normalKernel (inc (borelLocalSlot T read x U i).1)
        (slot_globalRow_inKernel T read x U i)=1 := by
      apply Subtype.ext
      change kernelAmbientMap (B).normalKernel (inc (borelLocalSlot T read x U i).1)=1
      exact (congrArg (kernelAmbientMap (B).normalKernel) (congrArg Prod.fst hs)).trans (map_one _)
    rw [he,map_one,localScoreRepair,show (borelLocalSlot T read x U i).2=1 from congrArg Prod.snd hs,ite_self]
  · have hAd : 0<(Uglobal).card ∧ (Uglobal).card≤n+1 := by
      by_contra hn
      rw [completedRows,dite_eq_right hn] at hs
      exact List.not_mem_nil hs
    let P : AdmittedSupport J (n+1) := ⟨Uglobal,hAd⟩
    let z : {z // z∈completedRows T read Uglobal} := ⟨rowImage T x (borelLocalSlot T read x U i),hs⟩
    have hz : decodedRowInModule T read P z∈decodedAssignments T read P :=
      List.mem_map.mpr ⟨z,List.mem_attach _ _,rfl⟩
    by_cases h : localScoreConsistent T read x U
    · rw [localScoreRepair,ite_eq_left h]
      exact (G).mergeLocalAssign_read (B).normalKernel_deletionInvariant (n+1) hc (decodedAssignments T read)
        P ((localScoreConsistent_iff_assignments T read x U hAd).mp h) _ hz
    · rw [localScoreRepair,ite_eq_right h]
      have hn := fun hA=>
        h ((localScoreConsistent_iff_assignments T read x U hAd).mpr hA)
      change (G).glueLocalValues (B).normalKernel_deletionInvariant (n+1) hc
        (fun Q=>DeletableGenerators.extendLocalOrZero (decodedAssignments T read Q))
        (decodedRowInModule T read P z).1.val=0
      rw [(G).glueLocalValues_read (B).normalKernel_deletionInvariant (n+1) hc _ P,
        DeletableGenerators.extendLocalOrZero_inconsistent _ hn]
      rfl

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.localScoreRepair_literal

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open scoped Classical
open BorelWordTests
noncomputable section
open Classical

variable (T : Set Law) {J V : Type} [CommGroup V] {n : ℕ}
variable (read : ∀ k : Fin (n+1),(Fin (k.val+1)→J)→PayloadPalette T V (n+1))

abbrev LocalCertStep (r : ℕ) := RelativelyFree T (Fin r) × (Finset (Fin r)×RowIndex) × Bool
abbrev LocalCertificate (r : ℕ) := List (LocalCertStep T r)

def localCertStepWord {r : ℕ} (x : Fin r→J) (a : LocalCertStep T r) : RelativelyFree T (Fin r) :=
  stepWord (a.1,(borelLocalSlot T read x a.2.1.1 a.2.1.2).1,a.2.2)

def localCertWord {r : ℕ} (x : Fin r→J) (L : LocalCertificate T r) : RelativelyFree T (Fin r) :=
  (L.map (localCertStepWord T read x)).prod

def localCertScore {r : ℕ} (x : Fin r→J) (L : LocalCertificate T r) : V :=
  (L.map (fun a=>signed a.2.2 (localScoreRepair T read x a.2.1.1 a.2.1.2))).prod

theorem localCert_exists {r : ℕ} (x : Fin r→J) (w : RelativelyFree T (Fin r))
    (hw : w∈(decodedBank T (localReadFor T read x)).normalKernel) :
    ∃ L : LocalCertificate T r,localCertWord T read x L=w := by
  obtain ⟨L,hL,hw⟩ := (normalClosure_iff_certificate _ w).mp hw
  suffices h : ∀ C : ConjugateCertificate (RelativelyFree T (Fin r)),
      CertificateFor (decodedBank T (localReadFor T read x)).allWords C →
        ∃ Z : LocalCertificate T r,localCertWord T read x Z=wordRead C by
    obtain ⟨Z,hz⟩ := h L hL
    exact ⟨Z,hz.trans hw⟩
  intro C
  induction C with
  | nil => exact fun _=>⟨[],rfl⟩
  | cons a L ih =>
    intro hL
    obtain ⟨U,v,hv⟩ := hL a (List.mem_cons_self ..)
    obtain ⟨i,hi⟩ := borelLocalSlot_hits T read x U (a.2.1,v) hv
    obtain ⟨Z,hZ⟩ := ih (fun p hp=>hL p (List.mem_cons_of_mem a hp))
    refine ⟨(a.1,(U,i),a.2.2)::Z,?_⟩
    change stepWord (a.1,(borelLocalSlot T read x U i).1,a.2.2)*localCertWord T read x Z=
      stepWord a*wordRead L
    rw [hZ,congrArg Prod.fst hi]

variable [LinearOrder J] {r : ℕ} (x : Fin r↪o J)

local notation "B" => decodedBank T read
local notation "K" => BrunnianBank.normalKernel B
local notation "inc" => relFreeIncluded T x.toEmbedding

def localCertStepInKernel (a : LocalCertStep T r) : K :=
  let z := inc (borelLocalSlot T read x a.2.1.1 a.2.1.2).1
  let zh := slot_globalRow_inKernel T read x a.2.1.1 a.2.1.2
  ⟨inc a.1*signed a.2.2 z*(inc a.1)⁻¹,
    (inferInstance : (K).Normal).conj_mem _ (by
      cases h : a.2.2
      · simpa only [signed,Bool.false_eq_true,ite_false] using (K).inv_mem zh
      · simpa only [signed,ite_true] using zh) _⟩

theorem localCertStepInKernel_read (a : LocalCertStep T r) :
    (localCertStepInKernel T read x a).val= inc (localCertStepWord T read x a) := by
  change inc a.1*signed a.2.2 (inc (borelLocalSlot T read x a.2.1.1 a.2.1.2).1)*(inc a.1)⁻¹=
    inc (a.1*signed a.2.2 (borelLocalSlot T read x a.2.1.1 a.2.1.2).1*a.1⁻¹)
  cases h : a.2.2 <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true,map_mul,map_inv]

theorem localCertStepInKernel_value (hc : centralLayer (RelativelyFree T J) (n+1)=⊥)
    (a : LocalCertStep T r) :
    decodedChosenValues T read hc (kernelProjection K (localCertStepInKernel T read x a))=
      signed a.2.2 (localScoreRepair T read x a.2.1.1 a.2.1.2) := by
  let z := inc (borelLocalSlot T read x a.2.1.1 a.2.1.2).1
  let hz := slot_globalRow_inKernel T read x a.2.1.1 a.2.1.2
  let k := kernelElem K z hz
  have hk : (kernelAmbientMap K z)∈Subgroup.center (KernelAmbient K) :=
    kernelCentral_le_center _ k.property
  have hh : (kernelAmbientMap K (inc a.1))*(kernelAmbientMap K z)=
      (kernelAmbientMap K z)*(kernelAmbientMap K (inc a.1)) := Subgroup.mem_center_iff.mp hk _
  have hEval : kernelProjection K (localCertStepInKernel T read x a)=signed a.2.2 k := by
    apply Subtype.ext
    change kernelAmbientMap K (inc a.1*signed a.2.2 z*(inc a.1)⁻¹)=_
    cases h : a.2.2
    · simp only [signed,Bool.false_eq_true,ite_false,map_mul,map_inv]
      have hComm : Commute (kernelAmbientMap K (inc a.1)) (kernelAmbientMap K z) := hh
      have hInv := (hComm.inv_right).eq
      rw [hInv,mul_assoc,mul_inv_cancel,mul_one]
      rfl
    · simp only [signed,ite_true,map_mul,map_inv]
      rw [hh,mul_assoc,mul_inv_cancel,mul_one]
      rfl
  rw [hEval]
  have hv := localScoreRepair_literal T read x a.2.1.1 hc a.2.1.2
  change decodedChosenValues T read hc k=localScoreRepair T read x a.2.1.1 a.2.1.2 at hv
  cases h : a.2.2 <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true,map_inv,hv]

def localCertInKernel (L : LocalCertificate T r) : K :=
  (L.map (localCertStepInKernel T read x)).prod

theorem localCertInKernel_read (L : LocalCertificate T r) :
    (localCertInKernel T read x L).val=inc (localCertWord T read x L) := by
  induction L with
  | nil => exact (map_one _).symm
  | cons a L ih =>
    change (localCertStepInKernel T read x a).val*(localCertInKernel T read x L).val=
      inc (localCertStepWord T read x a*localCertWord T read x L)
    rw [map_mul,localCertStepInKernel_read,ih]

theorem localCertInKernel_value (hc : centralLayer (RelativelyFree T J) (n+1)=⊥)
    (L : LocalCertificate T r) :
    decodedChosenValues T read hc (kernelProjection K (localCertInKernel T read x L))=
      localCertScore T read x L := by
  induction L with
  | nil => simp [localCertInKernel,localCertScore]
  | cons a L ih =>
    change decodedChosenValues T read hc (kernelProjection K (localCertStepInKernel T read x a *
      localCertInKernel T read x L))=signed a.2.2 (localScoreRepair T read x a.2.1.1 a.2.1.2)*
      localCertScore T read x L
    rw [map_mul,map_mul,localCertStepInKernel_value,ih]

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.localCert_exists
#print axioms InvariantsUniversality.Deletion.EquationalGroups.localCertInKernel_value

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open scoped Classical
open BorelWordTests Cardinal
noncomputable section
open Classical

variable (T : Set Law) {J V : Type} [CommGroup V] {n : ℕ}
variable (read : ∀ k : Fin (n+1),(Fin (k.val+1)→J)→PayloadPalette T V (n+1))

def enumLocalCertificate (r : ℕ) : ℕ→LocalCertificate T r :=
  let _ := finite_relativelyFree_countable T r
  (exists_surjective_nat (LocalCertificate T r)).choose

theorem enumLocalCertificate_surjective (r : ℕ) : Function.Surjective (enumLocalCertificate T r) :=
  let _ := finite_relativelyFree_countable T r
  (exists_surjective_nat (LocalCertificate T r)).choose_spec

def etaOnSortedWords {r : ℕ} (x : Fin r→J) (w : RelativelyFree T (Fin r)) : V :=
  firstCorrectedValue
    (fun x j=>localCertWord T read x (enumLocalCertificate T r j)=w)
    (fun j x=>localCertScore T read x (enumLocalCertificate T r j)) x

section
variable [MeasurableSpace J] [MeasurableSpace V] [MeasurableSingletonClass V]
variable (hRead : BorelRowWords T read)
variable (hValue : ∀ k : Fin (n+1),∀ j : ℕ,
      Measurable (fun x : Fin (k.val+1)→J=>(((read k x) k).getD j (1,1)).2))
variable (hM : Measurable (fun p : V×V=>p.1*p.2)) (hI : Measurable (fun x : V=>x⁻¹))

omit [MeasurableSingletonClass V] in
include hRead hValue in
theorem localCertWord_measurable {r : ℕ} (L : LocalCertificate T r) :
    Measurable (fun x : Fin r→J=>localCertWord T read x L) := by
  let _ := finite_relativelyFree_countable T r
  let F := RelativelyFree T (Fin r)
  have hm : Measurable (fun x : F×F=>x.1*x.2) := Measurable.of_discrete
  have hi : Measurable (fun x : F=>x⁻¹) := Measurable.of_discrete
  induction L with
  | nil => exact measurable_const
  | cons a L ih =>
    have hS : Measurable (fun x : Fin r→J=>localCertStepWord T read x a) := by
      have f := (borelLocalSlot_measurable T read hRead hValue a.2.1.1 a.2.1.2).fst
      have g : Measurable (fun x : Fin r→J=>signed a.2.2 (borelLocalSlot T read x a.2.1.1 a.2.1.2).1) := by
        cases h : a.2.2
        · simpa only [signed,h,Bool.false_eq_true,ite_false,Function.comp_def] using hi.comp f
        · simpa only [signed,h,ite_true] using f
      change Measurable (fun x : Fin r→J=>a.1*signed a.2.2 (borelLocalSlot T read x a.2.1.1 a.2.1.2).1*a.1⁻¹)
      exact hm.comp ((hm.comp (measurable_const.prodMk g)).prodMk measurable_const)
    exact hm.comp (hS.prodMk ih)

include hRead hValue hM hI in
theorem localCertScore_measurable {r : ℕ} (L : LocalCertificate T r) :
    Measurable (fun x : Fin r→J=>localCertScore T read x L) := by
  induction L with
  | nil => exact measurable_const
  | cons a L ih =>
    have hS : Measurable (fun x : Fin r→J=>signed a.2.2 (localScoreRepair T read x a.2.1.1 a.2.1.2)) := by
      have hf := localScoreRepair_measurable T read hRead hValue hM hI a.2.1.1 a.2.1.2
      cases h : a.2.2
      · simpa only [signed,h,Bool.false_eq_true,ite_false,Function.comp_def] using hI.comp hf
      · simpa only [signed,h,ite_true] using hf
    exact hM.comp (hS.prodMk ih)

include hRead hValue hM hI in
theorem etaOnSortedWords_measurable {r : ℕ} (w : RelativelyFree T (Fin r)) :
    Measurable (fun x : Fin r→J=>etaOnSortedWords T read x w) :=
  firstCorrectedValue_measurable _ _ (fun j=>
    (localCertWord_measurable T read hRead hValue (enumLocalCertificate T r j))
      (measurableSet_singleton w))
    (fun j=>localCertScore_measurable T read hRead hValue hM hI (enumLocalCertificate T r j))
end

variable [LinearOrder J]

theorem etaOnSortedWords_literal {r : ℕ} (hc : centralLayer (RelativelyFree T J) (n+1)=⊥)
    (x : Fin r↪o J) (w : RelativelyFree T (Fin r))
    (hw : relFreeIncluded T x.toEmbedding w∈(decodedBank T read).normalKernel) :
    etaOnSortedWords T read x w=decodedChosenValues T read hc
      (kernelElem (decodedBank T read).normalKernel (relFreeIncluded T x.toEmbedding w) hw) := by
  have hL : w∈(decodedBank T (localReadFor T read x)).normalKernel := by
    have h := (included_mem_actualKernel_iff T read x.toEmbedding w).mp hw
    rwa [projectedRows_pullback] at h
  obtain ⟨L,hwL⟩ := localCert_exists T read x w hL
  obtain ⟨j,hj⟩ := enumLocalCertificate_surjective T r L
  let ok : (Fin r→J)→ℕ→Prop := fun x i=>localCertWord T read x (enumLocalCertificate T r i)=w
  let values : ℕ→(Fin r→J)→V := fun i x=>localCertScore T read x (enumLocalCertificate T r i)
  have heJ : ok x j := by
    change localCertWord T read x (enumLocalCertificate T r j)=w
    rw [hj]
    exact hwL
  exact firstCorrectedValue_reads ok values x ⟨j,heJ⟩ _ (by
    intro i hi
    have he : kernelProjection (decodedBank T read).normalKernel
        (localCertInKernel T read x (enumLocalCertificate T r i))=
        kernelElem (decodedBank T read).normalKernel (relFreeIncluded T x.toEmbedding w) hw := by
      apply Subtype.ext
      exact congrArg (kernelAmbientMap (decodedBank T read).normalKernel)
        ((localCertInKernel_read T read x _).trans (congrArg (relFreeIncluded T x.toEmbedding) hi))
    rw [←he]
    exact (localCertInKernel_value T read x hc _).symm)

def etaOnWords {r : ℕ} (x : Fin r→J) (w : RelativelyFree T (Fin r)) : V :=
  let s := enumerateTupleShape r (tupleShapeIndex x)
  etaOnSortedWords T read (x ∘ s.2.1) (relativeReindex T s.2.2 w)

def etaOnRawWords (z : PaddedWord J) : V :=
  etaOnWords T read (fun i : Fin z.1=>z.2.1 i.val) (wordsEnumerate T z.1 z.2.2)

theorem etaOnWords_literal (hc : centralLayer (RelativelyFree T J) (n+1)=⊥)
    {r : ℕ} (x : Fin r→J) (w : RelativelyFree T (Fin r))
    (hw : liftMarking T (relativelyFree_models T J) (markedGenerator T J ∘ x) w∈(decodedBank T read).normalKernel) :
    etaOnWords T read x w=decodedChosenValues T read hc
      (kernelElem (decodedBank T read).normalKernel (liftMarking T (relativelyFree_models T J)
        (markedGenerator T J ∘ x) w) hw) := by
  let s := enumerateTupleShape r (tupleShapeIndex x)
  have hs : s.Valid x := tupleShapeIndex_valid x
  let e : Fin s.1↪o J := OrderEmbedding.ofStrictMono (x ∘ s.2.1) hs.1
  have h : relFreeIncluded T e.toEmbedding (relativeReindex T s.2.2 w)=
      liftMarking T (relativelyFree_models T J) (markedGenerator T J ∘ x) w := by
    have he : (relFreeIncluded T e.toEmbedding).comp (relativeReindex T s.2.2)=
        liftMarking T (relativelyFree_models T J) (markedGenerator T J ∘ x) := by
      apply relativelyFree_ext T
      intro i
      change markedGenerator T J (x (s.2.1 (s.2.2 i)))=markedGenerator T J (x i)
      rw [hs.2 i]
    exact congrArg (fun f : RelativelyFree T (Fin r)→*RelativelyFree T J=>f w) he
  have hw' : relFreeIncluded T e.toEmbedding (relativeReindex T s.2.2 w)∈(decodedBank T read).normalKernel :=
    h.symm ▸ hw
  change etaOnSortedWords T read e (relativeReindex T s.2.2 w)=_
  rw [etaOnSortedWords_literal T read hc e _ hw']
  apply congrArg (decodedChosenValues T read hc)
  apply Subtype.ext
  exact congrArg (kernelAmbientMap (decodedBank T read).normalKernel) h

theorem etaOnRawWords_literal (hc : centralLayer (RelativelyFree T J) (n+1)=⊥)
    (z : PaddedWord J) (hz : rawWordEval T z∈(decodedBank T read).normalKernel) :
    etaOnRawWords T read z=decodedChosenValues T read hc (kernelElem (decodedBank T read).normalKernel (rawWordEval T z) hz) :=
  etaOnWords_literal T read hc _ _ hz

variable [MeasurableSpace J] [MeasurableSpace V]

theorem etaOnWords_measurable [MeasurableEq J] [MeasurableSingletonClass V]
    (hOrd : MeasurableSet {p : J×J | p.1<p.2})
    (hRead : BorelRowWords T read)
    (hValue : ∀ k : Fin (n+1),∀ j : ℕ,
      Measurable (fun x : Fin (k.val+1)→J=>(((read k x) k).getD j (1,1)).2))
    (hM : Measurable (fun p : V×V=>p.1*p.2)) (hI : Measurable (fun x : V=>x⁻¹))
    {r : ℕ} (w : RelativelyFree T (Fin r)) : Measurable (fun x=>etaOnWords T read x w) := by
  refine measurable_evaluate_countable _ (tupleShapeIndex_measurable hOrd r) (fun k x=>
    let s := enumerateTupleShape r k
    etaOnSortedWords T read (x ∘ s.2.1) (relativeReindex T s.2.2 w)) ?_ (fun _=>rfl)
  intro k
  exact (etaOnSortedWords_measurable T read hRead hValue hM hI _).comp
    (Measurable.of_eval fun _=>measurable_pi_apply _)

theorem etaOnRawWords_measurable [MeasurableEq J] [MeasurableSingletonClass V]
    (hOrd : MeasurableSet {p : J×J | p.1<p.2})
    (hRead : BorelRowWords T read)
    (hValue : ∀ k : Fin (n+1),∀ j : ℕ,
      Measurable (fun x : Fin (k.val+1)→J=>(((read k x) k).getD j (1,1)).2))
    (hM : Measurable (fun p : V×V=>p.1*p.2)) (hI : Measurable (fun x : V=>x⁻¹)) :
    Measurable (etaOnRawWords T read) := by
  refine measurable_evaluate_countable _
    (measurable_fst.prodMk measurable_snd.snd : Measurable (fun z : PaddedWord J=>(z.1,z.2.2)))
    (fun k z=>etaOnWords T read (fun i : Fin k.1=>z.2.1 i.val) (wordsEnumerate T k.1 k.2)) ?_ (fun _=>rfl)
  intro k
  exact (etaOnWords_measurable T read hOrd hRead hValue hM hI _).comp
    (Measurable.of_eval fun i=>(measurable_pi_apply i.val).comp measurable_snd.fst)

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.etaOnRawWords_literal
#print axioms InvariantsUniversality.Deletion.EquationalGroups.etaOnSortedWords_measurable

#print axioms InvariantsUniversality.Deletion.EquationalGroups.etaOnRawWords_measurable

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open scoped Classical CentralPushout
open CentralPushout CocycleRealization InvariantsUniversality.BorelTensors
noncomputable section
open Classical

variable (T : Set Law) {J V : Type} [LinearOrder J] [CommGroup V] {n : ℕ}
variable (read : ∀ k : Fin (n+1),(Fin (k.val+1)→J)→PayloadPalette T V (n+1))
variable (j₀ : J)

local notation "B" => decodedBank T read
local notation "K" => BrunnianBank.normalKernel (decodedBank T read)
local notation "A₀" => kernelCentral K
local notation "Dq" => quotientCutFamily T read
local notation "cq" => canonQuotientMulEquiv T read j₀
local notation "Qb" => CanonicalQuotient T read j₀

def toCanonicalQuotient : KernelAmbient K→*Qb :=
  (cq).symm.toMonoidHom.comp (QuotientGroup.lift (kernelCommutator K) (quotientBankProj T read)
    (by
      change kernelCommutator K ≤ (QuotientGroup.mk' K).ker
      rw [QuotientGroup.ker_mk', kernelCommutator]
      exact Subgroup.commutator_le_right _ _))

def canonicalSection (q : Qb) : KernelAmbient K :=
  kernelAmbientMap K (rawWordEval T q.val)

theorem canonicalSection_rightInv :
    Function.RightInverse (canonicalSection T read j₀) (toCanonicalQuotient T read j₀) := by
  intro q
  change (cq).symm ((cq) q)=q
  exact (cq).symm_apply_apply q

theorem toCanonicalQuotient_ker : (toCanonicalQuotient T read j₀).ker=A₀ := by
  ext z
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective (kernelCommutator K) z
  constructor
  · intro hz
    have h : quotientBankProj T read w=1 := by
      apply (cq).symm.injective
      rw [map_one]
      exact hz
    exact ⟨w,(QuotientGroup.eq_one_iff _).mp h,rfl⟩
  · rintro ⟨v,hv,hEq⟩
    have he : toCanonicalQuotient T read j₀ (kernelAmbientMap K v)=1 := by
      change (cq).symm (quotientBankProj T read v)=1
      rw [show quotientBankProj T read v=1 from (QuotientGroup.eq_one_iff _).mpr hv,map_one]
    change toCanonicalQuotient T read j₀ (kernelAmbientMap K w)=1
    have hh := congrArg (toCanonicalQuotient T read j₀) hEq
    change toCanonicalQuotient T read j₀ (kernelAmbientMap K v)=
      toCanonicalQuotient T read j₀ (kernelAmbientMap K w) at hh
    exact hh.symm.trans he

theorem one_paddedRepresentative_width :
    (paddedRepresentative T read j₀ (1 : QuotientOfBank T read)).1=0 := by
  have h : (Dq).Supports ∅ (1 : QuotientOfBank T read) := (Dq).cutEmpty 1
  have he : (Dq).leastSupport (1 : QuotientOfBank T read)=∅ :=
    Finset.subset_empty.mp ((Dq).leastSupport_subset h)
  change ((Dq).leastSupport (1 : QuotientOfBank T read)).card=0
  rw [he,Finset.card_empty]

theorem one_paddedRepresentative_index :
    (paddedRepresentative T read j₀ (1 : QuotientOfBank T read)).2.2=0 := by
  let W := quotientWords T read
  let q : QuotientOfBank T read := 1
  have hu (S : Finset J) : W.word S 0=q := by
    change quotientBankProj T read (relFreeIncluded T (sortedRoster S).toEmbedding (wordsEnumerate T S.card 0))=1
    rw [show wordsEnumerate T S.card 0=1 from rfl,map_one,map_one]
  have hm := ((Dq).canonicalWord W q).property.2
  change ∀ j < (Dq).minWord W q,W.word ((Dq).leastSupport q) j≠
    W.word ((Dq).leastSupport q) ((Dq).minWord W q) at hm
  rw [(Dq).minWord_read W q] at hm
  change (Dq).minWord W q=0
  by_contra h
  exact hm 0 (Nat.pos_of_ne_zero h) (hu _)

theorem canonicalSection_one : canonicalSection T read j₀ 1=1 := by
  let z := paddedRepresentative T read j₀ (1 : QuotientOfBank T read)
  have hK : z.2.2=0 := one_paddedRepresentative_index T read j₀
  change kernelAmbientMap K (rawWordEval T z)=1
  unfold rawWordEval
  rw [hK,show wordsEnumerate T z.1 0=1 from rfl,map_one,map_one]

instance canonicalQuotient_centralKernel : Fact ((toCanonicalQuotient T read j₀).ker≤Subgroup.center (KernelAmbient K)) :=
  ⟨by rw [toCanonicalQuotient_ker]; exact kernelCentral_le_center _⟩

variable (hc : centralLayer (RelativelyFree T J) (n+1)=⊥)

def canonicalEta : (toCanonicalQuotient T read j₀).ker→*V :=
  (decodedChosenValues T read hc).comp
    (MulEquiv.subgroupCongr (toCanonicalQuotient_ker T read j₀)).toMonoidHom

def actualKernelCocycle : Cocycle Qb V :=
  extensionCocycle (toCanonicalQuotient T read j₀) (canonicalSection T read j₀)
    (canonicalSection_rightInv T read j₀) (canonicalSection_one T read j₀) (canonicalEta T read j₀ hc)

def rawError (x y : Qb) : PaddedWord J :=
  rawProduct T (rawProduct T x.val y.val) (rawInverse T (x*y).val)

theorem rawError_read (x y : Qb) :
    kernelAmbientMap K (rawWordEval T (rawError T read j₀ x y))=
      errorWord (canonicalSection T read j₀) x y := by
  unfold rawError errorWord canonicalSection
  rw [rawWordEval_product,rawWordEval_product,rawWordEval_inverse,map_mul,map_mul,map_inv]

theorem rawError_kernel (x y : Qb) : rawWordEval T (rawError T read j₀ x y)∈K := by
  have h := errorWord_mem (toCanonicalQuotient T read j₀) (canonicalSection T read j₀)
    (canonicalSection_rightInv T read j₀) x y
  rw [←rawError_read T read j₀ x y,toCanonicalQuotient_ker] at h
  have he : ∀ w : RelativelyFree T J,kernelAmbientMap K w∈A₀ → w∈K := by
    intro w hw
    obtain ⟨u,hu,hEq⟩ := hw
    have hDiff := (QuotientGroup.eq_iff_div_mem (N:=kernelCommutator K)).mp hEq
    have hLe : kernelCommutator K ≤ K := by unfold kernelCommutator; exact Subgroup.commutator_le_right _ _
    have hIn : u/w∈K := hLe hDiff
    have hInv : (u/w)⁻¹∈K := (K).inv_mem hIn
    have hk := (K).mul_mem hInv hu
    have hWord : (u/w)⁻¹*u=w := by rw [div_eq_mul_inv]; group
    rwa [hWord] at hk
  exact he _ h

theorem actualKernelCocycle_read (x y : Qb) :
    (actualKernelCocycle T read j₀ hc).cost x y=etaOnRawWords T read (rawError T read j₀ x y) := by
  rw [etaOnRawWords_literal T read hc _ (rawError_kernel T read j₀ x y)]
  change decodedChosenValues T read hc _=decodedChosenValues T read hc _
  apply congrArg (decodedChosenValues T read hc)
  apply Subtype.ext
  exact (rawError_read T read j₀ x y).symm

theorem actualKernelCocycle_measurable [MeasurableSpace J] [MeasurableSpace V] [StandardBorelSpace J] [MeasurableSingletonClass V]
    (hOrd : MeasurableSet {p : J×J | p.1<p.2})
    (hRead : BorelRowWords T read)
    (hValue : ∀ k : Fin (n+1),∀ j : ℕ,
      Measurable (fun x : Fin (k.val+1)→J=>(((read k x) k).getD j (1,1)).2))
    (hM : Measurable (fun p : V×V=>p.1*p.2)) (hI : Measurable (fun x : V=>x⁻¹)) :
    Measurable (Function.uncurry (actualKernelCocycle T read j₀ hc).cost) := by
  have hQ := canonicalQuotient_ops T read hOrd hRead j₀
  have hX : Measurable (fun x : Qb×Qb=>x.1.val) := measurable_subtype_coe.comp measurable_fst
  have hY : Measurable (fun x : Qb×Qb=>x.2.val) := measurable_subtype_coe.comp measurable_snd
  have hZ : Measurable (fun x : Qb×Qb=>(x.1*x.2).val) := measurable_subtype_coe.comp hQ.1
  have hP : Measurable (fun p : Qb×Qb=>rawError T read j₀ p.1 p.2) :=
    (rawProduct_measurable T).comp (((rawProduct_measurable T).comp (hX.prodMk hY)).prodMk
      ((rawInverse_measurable T).comp hZ))
  have he : Function.uncurry (actualKernelCocycle T read j₀ hc).cost=
      fun p=>etaOnRawWords T read (rawError T read j₀ p.1 p.2) :=
    funext fun p=>actualKernelCocycle_read T read j₀ hc p.1 p.2
  rw [he]
  exact (etaOnRawWords_measurable T read hOrd hRead hValue hM hI).comp hP

theorem graph_canonicalEta :
    centralGraph (toCanonicalQuotient T read j₀).ker (canonicalEta T read j₀ hc)=
      centralGraph A₀ (decodedChosenValues T read hc) := by
  let e := MulEquiv.subgroupCongr (toCanonicalQuotient_ker T read j₀)
  ext p
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨e a,rfl⟩
  · rintro ⟨a,rfl⟩
    refine ⟨e.symm a,?_⟩
    apply Prod.ext
    · rfl
    · change (decodedChosenValues T read hc (e (e.symm a)))⁻¹=_
      rw [MulEquiv.apply_symm_apply]
      rfl

def actualBorelProductIso :
    (actualKernelCocycle T read j₀ hc).TwistedType ≃* NumericalReceiver T read hc :=
  (twistedPushoutIso (toCanonicalQuotient T read j₀) (canonicalSection T read j₀)
    (canonicalSection_rightInv T read j₀) (canonicalSection_one T read j₀) (canonicalEta T read j₀ hc)).trans
      (QuotientGroup.quotientMulEquivOfEq (graph_canonicalEta T read j₀ hc))

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.actualKernelCocycle_measurable
#print axioms InvariantsUniversality.Deletion.EquationalGroups.actualBorelProductIso

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open Cardinal InvariantsUniversality.KunenBorel InvariantsUniversality.BorelTensors
open CentralPushout CocycleRealization InvariantsUniversality.LevelDivision
open scoped Cardinal Classical CentralPushout LevelDivision
noncomputable section
open Classical

def borelGroupViaCoordinates {H W : Type} [Group H] [Group W] [MeasurableSpace W] [StandardBorelSpace W]
    (e : H≃*W) (hM : Measurable (fun p : W×W=>p.1*p.2)) (hI : Measurable (fun x : W=>x⁻¹)) :
    BorelGroupHost.{0} := by
  let _ : MeasurableSpace H := MeasurableSpace.comap e inferInstance
  have he : Measurable e := comap_measurable _
  refine ⟨H,inferInstance,inferInstance,measuredModelOfEquiv e.toEquiv,?_,?_⟩
  · apply measurable_comap_iff.mpr
    change Measurable (fun p : H×H=>e (p.1*p.2))
    simp only [map_mul]
    exact hM.comp ((he.comp measurable_fst).prodMk (he.comp measurable_snd))
  · apply measurable_comap_iff.mpr
    change Measurable (fun p : H=>e p⁻¹)
    simp only [map_inv]
    exact hI.comp he

variable (T : Set Law) {J V : Type} [LinearOrder J] [MeasurableSpace J] [MeasurableSpace V] [CommGroup V]
variable [StandardBorelSpace J] [StandardBorelSpace V] {n : ℕ}
variable (read : ∀ k : Fin (n+1),(Fin (k.val+1)→J)→PayloadPalette T V (n+1))
variable (j₀ : J) (hc : centralLayer (RelativelyFree T J) (n+1)=⊥)

def actualDecodedBorelHost
    (hOrd : MeasurableSet {p : J×J | p.1<p.2})
    (hRead : BorelRowWords T read)
    (hValue : ∀ k : Fin (n+1),∀ j : ℕ,
      Measurable (fun x : Fin (k.val+1)→J=>(((read k x) k).getD j (1,1)).2))
    (hM : Measurable (fun p : V×V=>p.1*p.2)) (hI : Measurable (fun x : V=>x⁻¹)) :
    BorelGroupHost.{0} := by
  let C := actualKernelCocycle T read j₀ hc
  let _ : StandardBorelSpace (CanonicalQuotient T read j₀) := CanonicalQuotient.standardBorel T read hOrd hRead j₀
  have hA := canonicalQuotient_ops T read hOrd hRead j₀
  have he := actualKernelCocycle_measurable T read j₀ hc hOrd hRead hValue hM hI
  have hOps := BorelOps_for_cocycle hA.1 hA.2 hM hI C he
  let mW : MeasurableSpace C.TwistedType :=
    inferInstanceAs (MeasurableSpace (CanonicalQuotient T read j₀×V))
  have hW : @StandardBorelSpace C.TwistedType mW := by
    change StandardBorelSpace (CanonicalQuotient T read j₀×V)
    exact inferInstance
  exact @borelGroupViaCoordinates _ C.TwistedType inferInstance inferInstance mW hW
    (actualBorelProductIso T read j₀ hc).symm hOps.1 hOps.2

def BorelCentralDeletionInternal (T : Set Law) (n : ℕ) : Prop :=
    ∃ B : BorelGroupHost.{0}, CentralDeletionClass T n B.carrier ∧
      ∀ (G : Type) [Group G],Cardinal.mk G≤Cardinal.continuum → CentralDeletionClass T n G →
        ∃ f : G→*B.carrier,Function.Injective f

def BorelCentralDeletionExternal (T : Set Law) (n : ℕ) : Prop :=
    ∃ B : BorelGroupHost.{0},
      ∀ (G : Type) [Group G],Cardinal.mk G≤Cardinal.continuum → CentralDeletionClass T n G →
        ∃ f : G→*B.carrier,Function.Injective f

theorem deletionClass_kunen_internal_upper
    (hK : Kunen ℝ)
    (hBound : ∀ (G : Type) [Group G],Models T G → centralLayer G (n+1)=⊥) :
    BorelCentralDeletionInternal T n := by
  obtain ⟨R,hR,hD⟩ := kunen_single_decoder ℝ hK
  have hE : Cardinal.mk Cantor≤Cardinal.mk ℝ := cantor_cardinal.trans_le Cardinal.mk_real.ge
  let eR : Cantor↪ℝ := (Cardinal.le_def _ _).mp hE |>.some
  have hD' : Decoder Cantor R := decoder_restrict hD eR
  let C := BorelAbelianDonor T
  let _ : StandardBorelSpace C := borelAbelianDonor_standardBorel T
  let rows := borelFixedRows (n:=n) T C R
  let j₀ : BorelTableLabel := toLex (toLex (fun _=>false),toLex (fun _=>false))
  let hc' := hBound (RelativelyFree T BorelTableLabel) (relativelyFree_models T _)
  let H := actualDecodedBorelHost T rows j₀ hc' borelTableLabel_order
    (borelFixedRows_diagonal_bits T C R hR) (borelFixedRows_diagonal_values T C R hR)
    (borelAbelianDonor_mul T) (borelAbelianDonor_inv T)
  refine ⟨H,?_,?_⟩
  · exact numericalReceiver_legal T rows hc' (abelianLawPart_models T BorelAbelianBase)
  · intro G _ hSize hG
    obtain ⟨P⟩ := prepare_guest (T:=T) (n:=n) Cardinal.aleph0_le_continuum hSize hG
    let F := P.lowerKernel
    have hProjected : Cardinal.mk P.projectedKernel ≤ Cardinal.continuum :=
      (Cardinal.mk_subtype_le _).trans hSize
    obtain ⟨f,hf⟩ := borelAbelianDonor_receives (A:=P.projectedKernel) T hProjected
      (Models_of_injective T hG.1 P.projectedKernel.subtype Subtype.val_injective)
    let η : kernelCentral F→*C := f.comp P.projectedKernelMap
    have hZero (w : RelativelyFree T P.labels) (hw : w∈F) :
        η (kernelElem F w hw)=1 ↔ w∈P.presentation.ker := by
      change f (P.projectedKernelMap (kernelElem F w hw))=1 ↔ _
      rw [←map_one f,hf.eq_iff]
      exact ⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩
    have hcG := hBound (RelativelyFree T P.labels) (relativelyFree_models T P.labels)
    let tag : P.labels↪CantorLex :=
      (Cardinal.le_def _ _).mp (P.labelBound.trans cantor_cardinal.ge) |>.some
    let _ : LinearOrder P.labels := LinearOrder.lift' tag tag.injective
    let orderTag : P.labels↪o CantorLex := OrderEmbedding.ofStrictMono tag (fun _ _ h=>h)
    let code (k : Fin (n+1)) (xs : Fin (k.val+1)→P.labels) :=
      payloadTable T F η hcG P.lastLayer_le (Function.Embedding.refl P.labels) k xs k
    obtain ⟨e,he⟩ := borelFixedRows_realizes_all T C R hD' P.labelBound orderTag code
    have hMatch : DecoderMatches T F η hcG P.lastLayer_le rows e := by
      intro S hS
      let k := supportArity S hS
      let s := (sortedSupport S hS).toEmbedding
      change (borelFixedRows T C R k (fun i=>e (s i)) k)=_
      rw [he k s]
      exact payloadTable_Read T F η hcG P.lastLayer_le (Function.Embedding.refl _) k s
    have hInvariant : (freeDeletable T P.labels).finiteCuts.Invariant F := by
      let deq := (inferInstance : DecidableEq P.labels)
      have h : P.eqLabel=deq := Subsingleton.elim _ _
      exact Eq.mp (congrArg (fun E=>@FiniteCuts.Invariant _ _ E _
        (@DeletableGenerators.finiteCuts _ _ E _ (@freeDeletable T P.labels E)) F) h) P.deletionInvariant
    obtain ⟨u,hu⟩ := matched_decoder_preserves_guest T F η hcG P.lastLayer_le rows e hMatch hInvariant hc'
      P.presentation.ker P.kernel_le hZero
    let E := QuotientGroup.quotientKerEquivOfSurjective P.presentation P.surjective
    exact ⟨u.comp E.symm.toMonoidHom,hu.comp E.symm.injective⟩

theorem deletionClass_exact_Borel
    (hn : 1≤n)
    (hBound : ∀ (G : Type) [Group G],Models T G → centralLayer G (n+1)=⊥)
    (hExact : ∃ (G : Type) (g : Group G), let _ := g; Models T G ∧ centralLayer G n≠⊥) :
    (Kunen ℝ ↔ BorelCentralDeletionInternal T n) ∧
      (Kunen ℝ ↔ BorelCentralDeletionExternal T n) := by
  have hInt : Kunen ℝ→BorelCentralDeletionInternal T n :=
    fun h=>deletionClass_kunen_internal_upper T h hBound
  have hWeak : BorelCentralDeletionInternal T n → BorelCentralDeletionExternal T n :=
    fun ⟨B,_,h⟩=>⟨B,h⟩
  have hRev : BorelCentralDeletionExternal T n → Kunen ℝ := by
    intro h
    obtain ⟨B,hB⟩ := h
    exact deletionClass_kunen_of_Borel_ambient (K:=ℝ) (Cardinal.mk_real.symm ▸ Cardinal.aleph0_le_continuum)
      (show 0<n by omega) hBound hExact B (fun G _ h1 h2=>hB G (h1.trans (Cardinal.mk_real).le) h2)
  exact ⟨⟨hInt,hRev ∘ hWeak⟩,⟨hWeak ∘ hInt,hRev⟩⟩

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.deletionClass_exact_Borel

@[expose] public section
namespace InvariantsUniversality.Deletion.EquationalGroups
open Cardinal IU.Root.Packing InvariantsUniversality.KunenBorel
open scoped Cardinal
noncomputable section
universe u

/-- The exact least budget for both the internal and arbitrary group hosts. -/
theorem deletionClass_least_number {T : Set Law} {n : ℕ}
    {δ a b : Cardinal.{u}} (hn : 1≤n) (hδ₀ : ℵ₀≤δ) (hδ : δ≤a) (ha : a≤2^δ)
    (hb : a≤b) (hPow : b^δ=b)
    (hBound : ∀ (G : Type u) [Group G],Models T G → centralLayer G (n+1)=⊥)
    (hEx : ∃ (G : Type u) (g : Group G),let _ := g; Models T G ∧ centralLayer G n≠⊥)
    (internal : Bool) :
    sInf {q | CentralDeletionHostBudget T n a b q internal}=ArrayNumber (n+1) a b Bitslot.{u} := by
  have hSet : {q | CentralDeletionHostBudget T n a b q internal}=
      Set.Ici (ArrayNumber (n+1) a b Bitslot.{u}) := by
    ext q
    exact deletionClass_exact_numerical T hn hδ₀ hδ ha hb hPow hBound hEx internal
  rw [hSet,csInf_Ici]

/-- Theorem 15.9.1, exact numerical and standard-Borel arms. -/
theorem printed_central_deletion_extension {T : Set Law} {n : ℕ} (hn : 1≤n)
    (hBound : ∀ (G : Type) [Group G],Models T G → centralLayer G (n+1)=⊥)
    (hEx : ∃ (G : Type) (g : Group G),let _ := g; Models T G ∧ centralLayer G n≠⊥) :
    (∀ δ a b : Cardinal.{0}, ℵ₀≤δ → δ≤a → a≤2^δ → a≤b → b^δ=b →
      ∀ internal : Bool,
        sInf {q | CentralDeletionHostBudget T n a b q internal}=ArrayNumber (n+1) a b Bitslot.{0}) ∧
      (Kunen ℝ ↔ BorelCentralDeletionInternal T n) ∧
      (Kunen ℝ ↔ BorelCentralDeletionExternal T n) :=
  ⟨fun _ _ _ hδ₀ hδ ha hb hPow b=>deletionClass_least_number hn hδ₀ hδ ha hb hPow hBound hEx b,
    deletionClass_exact_Borel T hn hBound hEx⟩

end
end InvariantsUniversality.Deletion.EquationalGroups

#print axioms InvariantsUniversality.Deletion.EquationalGroups.printed_central_deletion_extension
