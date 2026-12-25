import IU1581G3ReplaySortedWeakExact
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Module.Equiv.Basic
import IU1581PureFiniteIntegerSystemLiteralCore
import Mathlib.LinearAlgebra.Multilinear.Basic

set_option autoImplicit false

section

open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

structure AbBoundedCode (b : Cardinal.{u}) (n : ℕ) where
  verts : Set b.ord.ToType
  agroup : AddCommGroup verts
  killed : letI := agroup; ∀ x : verts, n • x = 0

theorem abBounded_size {b : Cardinal.{u}} {n : ℕ} (V : AbBoundedCode b n) :
    Cardinal.mk V.verts ≤ b :=
  (Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType b)

section AbNormalization
variable {A : Type u} [AddCommGroup A] {b : Cardinal.{u}} {n : ℕ}
variable (hn : ∀ x : A, n • x = 0) (hA : Cardinal.mk A ≤ b)

include hn in
def normalAb : AbBoundedCode b n :=
  let f := toOrdinalSlots hA
  let E := Equiv.ofInjective f f.injective
  letI := E.symm.addCommGroup
  ⟨Set.range f,inferInstance,fun x => by
    let e := E.symm.addEquiv
    apply e.injective
    rw [map_nsmul,map_zero]
    exact hn _⟩

def normalAbIso : letI := (normalAb hn hA).agroup; A ≃+ (normalAb hn hA).verts :=
  let f := toOrdinalSlots hA
  let E := Equiv.ofInjective f f.injective
  letI := E.symm.addCommGroup
  E.symm.addEquiv.symm

end AbNormalization

abbrev AbCode (b : Cardinal.{u}) := AbBoundedCode b 0

abbrev normalAnyAb {A : Type u} [AddCommGroup A] {b : Cardinal.{u}} (h : Cardinal.mk A ≤ b) :=
  normalAb (fun _ => zero_nsmul _) h

abbrev normalAnyAbIso {A : Type u} [AddCommGroup A] {b : Cardinal.{u}} (h : Cardinal.mk A ≤ b) :=
  normalAbIso (fun _ => zero_nsmul _) h

def normLinear {A : Type u} [AddCommGroup A] {b : Cardinal.{u}} (h : Cardinal.mk A ≤ b) :
    letI := (normalAnyAb h).agroup
    A ≃ₗ[ℤ] (normalAnyAb h).verts :=
  letI := (normalAnyAb h).agroup
  (normalAnyAbIso h).toIntLinearEquiv

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

structure SortedAddCode (S : SortedOperationSignature.{u}) (a : Cardinal.{u}) where
  carrier : S.sorts → AbCode a
  operate :
    letI : ∀ s, AddCommGroup (carrier s).verts := fun s => (carrier s).agroup
    ∀ f : S.Sym, MultilinearMap ℤ (fun i => (carrier (S.input f i)).verts) (carrier (S.output f)).verts

def SortedOrdinaryReceives {S : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (A : SortedAddCode S a) (H : SortedAddCode S b) : Prop :=
  letI : ∀ s, AddCommGroup (A.carrier s).verts := fun s => (A.carrier s).agroup
  letI : ∀ s, AddCommGroup (H.carrier s).verts := fun s => (H.carrier s).agroup
  ∃ e : ∀ s, (A.carrier s).verts →ₗ[ℤ] (H.carrier s).verts,
    (∀ s, Function.Injective (e s)) ∧ ∀ f x,
    H.operate f (fun i => e (S.input f i) (x i)) = e (S.output f) (A.operate f x)

def SortedPureReceives {S : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (A : SortedAddCode S a) (H : SortedAddCode S b) : Prop :=
  letI : ∀ s, AddCommGroup (A.carrier s).verts := fun s => (A.carrier s).agroup
  letI : ∀ s, AddCommGroup (H.carrier s).verts := fun s => (H.carrier s).agroup
  ∃ e : ∀ s, (A.carrier s).verts →ₗ[ℤ] (H.carrier s).verts,
    (∀ s, PureAddEmbedding (e s).toAddMonoidHom) ∧ ∀ f x,
    H.operate f (fun i => e (S.input f i) (x i)) = e (S.output f) (A.operate f x)

theorem SortedPureReceives.toOrdinary {S : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    {A : SortedAddCode S a} {H : SortedAddCode S b} (h : SortedPureReceives A H) :
    SortedOrdinaryReceives A H := by
  obtain ⟨e,he,hM⟩ := h
  exact ⟨e,fun s => (he s).1,hM⟩

def SortedAddCode.forget {S : SortedOperationSignature.{u}} {a : Cardinal.{u}}
    (A : SortedAddCode S a) : SortedSetCode S a :=
  letI : ∀ s, AddCommGroup (A.carrier s).verts := fun s => (A.carrier s).agroup
  ⟨fun s => (A.carrier s).verts,fun s => ⟨(0 : (A.carrier s).verts).val,Subtype.property _⟩,
    fun f x => A.operate f x⟩

def SortedOrdinaryCover (S : SortedOperationSignature.{u}) (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (SortedOrdinaryReceives (S:=S) (a:=a) (b:=b)) q

def SortedPureCover (S : SortedOperationSignature.{u}) (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (SortedPureReceives (S:=S) (a:=a) (b:=b)) q

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

section FinitaryClosure
variable {X I : Type u} (n : I → ℕ) (f : ∀ i, (Fin (n i) → X) → X)

def finitelyGeneratedStep (K : Set X) : Set X :=
  K ∪ Set.range (fun u : Σ i, Fin (n i) → K => f u.1 (fun j => (u.2 j).val))

def finitelyGeneratedStages (K : Set X) : ℕ → Set X
  | 0 => K
  | d+1 => finitelyGeneratedStep n f (finitelyGeneratedStages K d)

def finitelyGeneratedSubstructure (K : Set X) : Set X :=
  ⋃ d, finitelyGeneratedStages n f K d

theorem finitelyGeneratedSteps_mono (K : Set X) : Monotone (finitelyGeneratedStages n f K) :=
  monotone_nat_of_le_succ (fun _ => Set.subset_union_left)

theorem finitelyGeneratedSubstructure_contains (K : Set X) :
    K ⊆ finitelyGeneratedSubstructure n f K :=
  Set.subset_iUnion (finitelyGeneratedStages n f K) 0

theorem finitelyGeneratedSubstructure_closed (K : Set X) (i : I)
    (x : Fin (n i) → finitelyGeneratedSubstructure n f K) :
    f i (fun j => (x j).val) ∈ finitelyGeneratedSubstructure n f K := by
  have hx (j : Fin (n i)) : ∃ N : ℕ, ∀ d ≥ N, (x j).val ∈ finitelyGeneratedStages n f K d := by
    obtain ⟨N,hN⟩ := Set.mem_iUnion.mp (x j).property
    exact ⟨N,fun d hd => finitelyGeneratedSteps_mono n f K hd hN⟩
  obtain ⟨N,hN⟩ := finite_eventual_bound _ hx
  apply Set.mem_iUnion.mpr
  exact ⟨N+1,Or.inr ⟨⟨i,fun j => ⟨(x j).val,hN N le_rfl j⟩⟩,rfl⟩⟩

theorem finFunction_card {a : Cardinal.{u}} (ha : ℵ₀ ≤ a)
    {Y : Type u} (h : Cardinal.mk Y ≤ a) (m : ℕ) : Cardinal.mk (Fin m → Y) ≤ a := by
  rw [Cardinal.mk_arrow,Cardinal.mk_fin,Cardinal.lift_uzero,Cardinal.lift_natCast]
  exact (Cardinal.power_le_power_right h).trans (Cardinal.power_nat_le ha)

theorem finitelyGeneratedStep_card {a : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hI : Cardinal.mk I ≤ a) {K : Set X} (hK : Cardinal.mk K ≤ a) :
    Cardinal.mk (finitelyGeneratedStep n f K) ≤ a := by
  have hfun (i : I) := finFunction_card ha hK (n i)
  have hSigma : Cardinal.mk (Σ i, Fin (n i) → K) ≤ a := by
    rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_sum _ (fun _ : I => a) hfun).trans ?_
    rw [Cardinal.sum_const']
    exact (mul_le_mul' hI le_rfl).trans_eq (Cardinal.mul_eq_self ha)
  dsimp only [finitelyGeneratedStep]
  exact (Cardinal.mk_union_le _ _).trans
    ((add_le_add hK (Cardinal.mk_range_le.trans hSigma)).trans_eq (Cardinal.add_eq_self ha))

theorem finitelyGeneratedSubstructure_card {a : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hI : Cardinal.mk I ≤ a) {K : Set X} (hK : Cardinal.mk K ≤ a) :
    Cardinal.mk (finitelyGeneratedSubstructure n f K) ≤ a := by
  have h (d : ℕ) : Cardinal.mk (finitelyGeneratedStages n f K d) ≤ a := by
    induction d with
    | zero => exact hK
    | succ d hd => exact finitelyGeneratedStep_card n f ha hI hd
  unfold finitelyGeneratedSubstructure
  have hU := Cardinal.mk_iUnion_le_lift (finitelyGeneratedStages n f K)
  rw [Cardinal.mk_nat,Cardinal.lift_aleph0] at hU
  simp only [Cardinal.lift_uzero] at hU
  exact hU.trans ((mul_le_mul' ha (ciSup_le h)).trans_eq (Cardinal.mul_eq_self ha))
end FinitaryClosure

theorem PureAddEmbedding.restrict_codomain {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    {e : A →+ B} (he : PureAddEmbedding e) (K : AddSubgroup B) (hK : ∀ x, e x ∈ K) :
    PureAddEmbedding (e.codRestrict K hK) := by
  refine ⟨fun _ _ h => he.1 (congrArg Subtype.val h),fun m n M c h => ?_⟩
  obtain ⟨x,hx⟩ := h
  exact he.2 m n M c ⟨K.subtype ∘ x,hx.map K.subtype⟩

theorem pureAddEmbedding_with_leftInverse {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (e : A →+ B) (r : B →+ A) (h : Function.LeftInverse r e) :
    PureAddEmbedding e := by
  refine ⟨h.injective,fun m n M c hx => ?_⟩
  obtain ⟨x,hx⟩ := hx
  have he : r ∘ e ∘ c = c := funext (fun i => h (c i))
  exact ⟨r ∘ x,he ▸ hx.map r⟩

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

inductive SortedClosureRule (P : SortedOperationSignature.{u})
  | zero (s : P.sorts)
  | neg (s : P.sorts)
  | add (s : P.sorts)
  | named (f : P.Sym)

abbrev SortedClosureRule.arity {P : SortedOperationSignature.{u}} : SortedClosureRule P → ℕ
  | .zero _ => 0
  | .neg _ => 1
  | .add _ => 2
  | .named f => P.arity f

abbrev SortedClosureRule.target {P : SortedOperationSignature.{u}} : SortedClosureRule P → P.sorts
  | .zero s | .neg s | .add s => s
  | .named f => P.output f

abbrev SortedClosureRule.src {P : SortedOperationSignature.{u}} :
    (f : SortedClosureRule P) → Fin f.arity → P.sorts
  | .zero s,_ | .neg s,_ | .add s,_ => s
  | .named f,i => P.input f i

instance sortedClosureRule_countable {P : SortedOperationSignature.{u}}
    [Countable P.sorts] [Countable P.Sym] : Countable (SortedClosureRule P) := by
  let e : SortedClosureRule P → P.Sym ⊕ (P.sorts × Fin 3) :=
    fun f => match f with
    | .zero s => .inr (s,0)
    | .neg s => .inr (s,1)
    | .add s => .inr (s,2)
    | .named f => .inl f
  apply Function.Injective.countable (f:=e)
  intro x y h
  cases x <;> cases y <;> simp_all [e]

section SortedCut
variable {P : SortedOperationSignature.{u}} {c : Cardinal.{u}} (H : SortedAddCode P c)
local instance generatedSortedOriginalGroup (s : P.sorts) : AddCommGroup (H.carrier s).verts := (H.carrier s).agroup

abbrev RawSortedPoint := Σ s : P.sorts, (H.carrier s).verts

def typedClosureOperation : (f : SortedClosureRule P) →
    (∀ i, (H.carrier (f.src i)).verts) → (H.carrier f.target).verts
  | .zero _,_ => 0
  | .neg _,x => -x 0
  | .add _,x => x 0 + x 1
  | .named f,x => H.operate f x

def untypedClosureOperation (q : RawSortedPoint H) (f : SortedClosureRule P)
    (x : Fin f.arity → RawSortedPoint H) : RawSortedPoint H :=
  if h : ∃ v : ∀ i, (H.carrier (f.src i)).verts, ∀ i, x i = ⟨f.src i,v i⟩ then
    ⟨f.target,typedClosureOperation H f h.choose⟩ else q

theorem untypedClosureOperation_typed (q : RawSortedPoint H) (f : SortedClosureRule P)
    (v : ∀ i, (H.carrier (f.src i)).verts) :
    untypedClosureOperation H q f (fun i => ⟨f.src i,v i⟩) =
      ⟨f.target,typedClosureOperation H f v⟩ := by
  have h : ∃ w : ∀ i, (H.carrier (f.src i)).verts,
      ∀ i, (⟨f.src i,v i⟩ : RawSortedPoint H) = ⟨f.src i,w i⟩ := ⟨v,fun _ => rfl⟩
  unfold untypedClosureOperation
  rw [dite_eq_left h]
  have he : h.choose = v := funext (fun i =>
    eq_of_heq (Sigma.mk.inj_iff.mp (h.choose_spec i).symm).2)
  rw [he]

def rawSortedGenerated (q : RawSortedPoint H) (K : Set (RawSortedPoint H)) : Set (RawSortedPoint H) :=
  finitelyGeneratedSubstructure SortedClosureRule.arity (untypedClosureOperation H q) K

theorem rawSortedGenerated_closed (q : RawSortedPoint H) (K : Set (RawSortedPoint H))
    (f : SortedClosureRule P) (x : ∀ i, (H.carrier (f.src i)).verts)
    (h : ∀ i, (⟨f.src i,x i⟩ : RawSortedPoint H) ∈ rawSortedGenerated H q K) :
    (⟨f.target,typedClosureOperation H f x⟩ : RawSortedPoint H) ∈ rawSortedGenerated H q K := by
  have hu := finitelyGeneratedSubstructure_closed SortedClosureRule.arity (untypedClosureOperation H q) K f
    (fun i => (⟨⟨f.src i,x i⟩,h i⟩ : rawSortedGenerated H q K))
  rw [untypedClosureOperation_typed] at hu
  exact hu

def generatedSortGroup (q : RawSortedPoint H) (K : Set (RawSortedPoint H)) (s : P.sorts) :
    AddSubgroup (H.carrier s).verts where
  carrier := {x | (⟨s,x⟩ : RawSortedPoint H) ∈ rawSortedGenerated H q K}
  zero_mem' := rawSortedGenerated_closed H q K (.zero s) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  add_mem' := fun {x y} hx hy => by
    change (⟨s,x⟩ : RawSortedPoint H) ∈ rawSortedGenerated H q K at hx
    change (⟨s,y⟩ : RawSortedPoint H) ∈ rawSortedGenerated H q K at hy
    refine rawSortedGenerated_closed H q K (.add s) (fun i => if i = 0 then x else y) (fun i => ?_)
    change (⟨s,(if i = 0 then x else y)⟩ : RawSortedPoint H) ∈ rawSortedGenerated H q K
    by_cases hi : i = 0
    · simpa only [ite_eq_left hi] using hx
    · simpa only [ite_eq_right hi] using hy
  neg_mem' := fun {x} hx => rawSortedGenerated_closed H q K (.neg s) (fun _ => x) (fun _ => hx)

theorem generatedSortGroup_iff (q : RawSortedPoint H) (K : Set (RawSortedPoint H)) (s : P.sorts)
    (x : (H.carrier s).verts) : x ∈ generatedSortGroup H q K s ↔
      (⟨s,x⟩ : RawSortedPoint H) ∈ rawSortedGenerated H q K := Iff.rfl

theorem generatedSortGroup_card [Countable P.sorts] [Countable P.Sym] {b : Cardinal.{u}}
    (hb : ℵ₀ ≤ b) (q : RawSortedPoint H) (K : Set (RawSortedPoint H)) (hK : Cardinal.mk K ≤ b)
    (s : P.sorts) : Cardinal.mk (generatedSortGroup H q K s) ≤ b := by
  let e (x : generatedSortGroup H q K s) : rawSortedGenerated H q K := ⟨⟨s,x.val⟩,(generatedSortGroup_iff H q K s x.val).mp x.property⟩
  have he : Function.Injective e := by
    intro x y h
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2)
  exact (Cardinal.mk_le_of_injective he).trans
    (finitelyGeneratedSubstructure_card _ _ hb (Cardinal.mk_le_aleph0.trans hb) hK)

def generatedSortedOp (q : RawSortedPoint H) (K : Set (RawSortedPoint H)) (f : P.Sym) :
    MultilinearMap ℤ (fun i => generatedSortGroup H q K (P.input f i)) (generatedSortGroup H q K (P.output f)) :=
  ((H.operate f).compLinearMap (fun i => (generatedSortGroup H q K (P.input f i)).subtype.toIntLinearMap)).codRestrict
    (generatedSortGroup H q K (P.output f)).toIntSubmodule
    (fun x => rawSortedGenerated_closed H q K (.named f) (fun i => (x i).val) (fun i => (generatedSortGroup_iff H q K (P.input f i) (x i).val).mp (x i).property))
end SortedCut

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem PureAddEmbedding.comp {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f : A →+ B} {g : B →+ C} (hg : PureAddEmbedding g) (hf : PureAddEmbedding f) :
    PureAddEmbedding (g.comp f) := by
  refine ⟨hg.1.comp hf.1,fun m n M c h => ?_⟩
  exact hf.2 m n M c (hg.2 m n M (f ∘ c) h)

section Normalize
variable {P : SortedOperationSignature.{u}} [Countable P.sorts] [Countable P.Sym]
variable {b c : Cardinal.{u}} (hb : ℵ₀ ≤ b) (H : SortedAddCode P c)
local instance genCodeOriginalGroup (s : P.sorts) : AddCommGroup (H.carrier s).verts := (H.carrier s).agroup
variable (q : RawSortedPoint H) (K : Set (RawSortedPoint H)) (hK : Cardinal.mk K ≤ b)

def normalizedGeneratedCode : SortedAddCode P b :=
  let hs := generatedSortGroup_card H hb q K hK
  letI : ∀ s, AddCommGroup (normalAnyAb (hs s)).verts := fun s => (normalAnyAb (hs s)).agroup
  ⟨fun s => normalAnyAb (hs s),fun f =>
    (normLinear (hs (P.output f))).toLinearMap.compMultilinearMap
      ((generatedSortedOp H q K f).compLinearMap
        (fun i => (normLinear (hs (P.input f i))).symm.toLinearMap))⟩

theorem pure_guest_into_generated_code {a : Cardinal.{u}} (A : SortedAddCode P a) :
    letI : ∀ s, AddCommGroup (A.carrier s).verts := fun s => (A.carrier s).agroup
    ∀ (e : ∀ s, (A.carrier s).verts →ₗ[ℤ] (H.carrier s).verts),
      (∀ s, PureAddEmbedding (e s).toAddMonoidHom) →
      (∀ f x, H.operate f (fun i => e (P.input f i) (x i)) = e (P.output f) (A.operate f x)) →
      (∀ s x, (⟨s,e s x⟩ : RawSortedPoint H) ∈ K) →
      SortedPureReceives A (normalizedGeneratedCode hb H q K hK) := by
  intro e he hM hB
  let : ∀ s, AddCommGroup (A.carrier s).verts := fun s => (A.carrier s).agroup
  let hs := generatedSortGroup_card H hb q K hK
  let : ∀ s, AddCommGroup (normalAnyAb (hs s)).verts := fun s => (normalAnyAb (hs s)).agroup
  let : ∀ s, AddCommGroup ((normalizedGeneratedCode hb H q K hK).carrier s).verts :=
    fun s => ((normalizedGeneratedCode hb H q K hK).carrier s).agroup
  have hIn (s : P.sorts) (x : (A.carrier s).verts) : e s x ∈ generatedSortGroup H q K s :=
    (generatedSortGroup_iff H q K s _).mpr (finitelyGeneratedSubstructure_contains _ _ _ (hB s x))
  let g (s : P.sorts) : (A.carrier s).verts →ₗ[ℤ] generatedSortGroup H q K s :=
    ((e s).toAddMonoidHom.codRestrict _ (hIn s)).toIntLinearMap
  have hg (s : P.sorts) : PureAddEmbedding (g s).toAddMonoidHom :=
    (he s).restrict_codomain _ (hIn s)
  let l (s : P.sorts) := (normLinear (hs s)).toLinearMap.comp (g s)
  have hl (s : P.sorts) : PureAddEmbedding (l s).toAddMonoidHom :=
    (pureAddEmbedding_with_leftInverse (normLinear (hs s)).toLinearMap.toAddMonoidHom
      (normLinear (hs s)).symm.toLinearMap.toAddMonoidHom
      (normLinear (hs s)).symm_apply_apply).comp (hg s)
  refine ⟨l,hl,fun f x => ?_⟩
  change normLinear (hs (P.output f)) (generatedSortedOp H q K f (fun i =>
      (normLinear (hs (P.input f i))).symm (normLinear (hs (P.input f i)) (g (P.input f i) (x i))))) =
    normLinear (hs (P.output f)) (g (P.output f) (A.operate f x))
  simp only [LinearEquiv.symm_apply_apply]
  apply congrArg (normLinear (hs (P.output f)))
  apply Subtype.ext
  exact hM f x
end Normalize

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def normalizedSortedAdd {P : SortedOperationSignature.{u}} {b : Cardinal.{u}}
    (X : P.sorts → Type u) [∀ s, AddCommGroup (X s)] (h : ∀ s, Cardinal.mk (X s) ≤ b)
    (op : ∀ f : P.Sym, MultilinearMap ℤ (fun i => X (P.input f i)) (X (P.output f))) :
    SortedAddCode P b :=
  letI : ∀ s, AddCommGroup (normalAnyAb (h s)).verts := fun s => (normalAnyAb (h s)).agroup
  ⟨fun s => normalAnyAb (h s),fun f => (normLinear (h (P.output f))).toLinearMap.compMultilinearMap
    ((op f).compLinearMap (fun i => (normLinear (h (P.input f i))).symm.toLinearMap))⟩

theorem into_normalizedSortedAdd {P : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (A : SortedAddCode P a) (X : P.sorts → Type u) [∀ s, AddCommGroup (X s)] (h : ∀ s, Cardinal.mk (X s) ≤ b)
    (op : ∀ f : P.Sym, MultilinearMap ℤ (fun i => X (P.input f i)) (X (P.output f))) :
    letI : ∀ s, AddCommGroup (A.carrier s).verts := fun s => (A.carrier s).agroup
    ∀ (e : ∀ s, (A.carrier s).verts →ₗ[ℤ] X s),
      (∀ s, PureAddEmbedding (e s).toAddMonoidHom) →
      (∀ f x, op f (fun i => e (P.input f i) (x i)) = e (P.output f) (A.operate f x)) →
      SortedPureReceives A (normalizedSortedAdd X h op) := by
  intro e he hM
  let : ∀ s, AddCommGroup (A.carrier s).verts := fun s => (A.carrier s).agroup
  let : ∀ s, AddCommGroup (normalAnyAb (h s)).verts := fun s => (normalAnyAb (h s)).agroup
  let : ∀ s, AddCommGroup ((normalizedSortedAdd X h op).carrier s).verts :=
    fun s => ((normalizedSortedAdd X h op).carrier s).agroup
  let m (s : P.sorts) := (normLinear (h s)).toLinearMap.comp (e s)
  have hp (s : P.sorts) : PureAddEmbedding (m s).toAddMonoidHom :=
    (pureAddEmbedding_with_leftInverse (normLinear (h s)).toLinearMap.toAddMonoidHom
      (normLinear (h s)).symm.toLinearMap.toAddMonoidHom
      (normLinear (h s)).symm_apply_apply).comp (he s)
  refine ⟨m,hp,fun f x => ?_⟩
  change normLinear (h (P.output f)) (op f (fun i =>
      (normLinear (h (P.input f i))).symm (normLinear (h (P.input f i)) (e (P.input f i) (x i))))) =
    normLinear (h (P.output f)) (e (P.output f) (A.operate f x))
  simp only [LinearEquiv.symm_apply_apply,hM]

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

section Pool
variable {P : SortedOperationSignature.{u}} {b : Cardinal.{u}} {I : Type u} (H : I → SortedAddCode P b)
local instance purePoolFactorGroup (i : I) (s : P.sorts) : AddCommGroup ((H i).carrier s).verts := ((H i).carrier s).agroup

abbrev purePoolAxis (s : P.sorts) := ∀ i, ((H i).carrier s).verts

theorem poolAxis_card (s : P.sorts) : Cardinal.mk (purePoolAxis H s) ≤ b ^ Cardinal.mk I := by
  let e (x : purePoolAxis H s) : I → Slot b := fun i => (x i).val
  have he : Function.Injective e := fun _ _ h => funext (fun i => Subtype.ext (congrFun h i))
  apply (Cardinal.mk_le_of_injective he).trans
  rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType]

def poolOperation (f : P.Sym) :
    MultilinearMap ℤ (fun j => purePoolAxis H (P.input f j)) (purePoolAxis H (P.output f)) :=
  MultilinearMap.pi (fun i =>
    ((H i).operate f).compLinearMap (fun _ => LinearMap.proj i))

theorem pool_single_matches (i : I) (f : P.Sym) (x : ∀ j, ((H i).carrier (P.input f j)).verts) :
    poolOperation H f (fun j => Pi.single (M:=fun l => ((H l).carrier (P.input f j)).verts) i (x j)) = Pi.single (M:=fun l => ((H l).carrier (P.output f)).verts) i ((H i).operate f x) := by
  funext k
  by_cases he : k = i
  · subst k
    change (H i).operate f (fun j => Pi.single (M:=fun l => ((H l).carrier (P.input f j)).verts) i (x j) i) = Pi.single (M:=fun l => ((H l).carrier (P.output f)).verts) i ((H i).operate f x) i
    simp only [Pi.single_eq_same]
  · change (H k).operate f (fun j => Pi.single (M:=fun l => ((H l).carrier (P.input f j)).verts) i (x j) k) = Pi.single (M:=fun l => ((H l).carrier (P.output f)).verts) i ((H i).operate f x) k
    rw [Pi.single_eq_of_ne he]
    exact ((H k).operate f).map_coord_zero (⟨0,P.positive f⟩ : Fin (P.arity f))
      (Pi.single_eq_of_ne he _)

def poolProductCode : SortedAddCode P (b ^ Cardinal.mk I) :=
  normalizedSortedAdd (purePoolAxis H) (poolAxis_card H) (poolOperation H)

def poolTaggedPoint (i : I) (s : P.sorts) (x : ((H i).carrier s).verts) : RawSortedPoint (poolProductCode H) :=
  letI : AddCommGroup (normalAnyAb (poolAxis_card H s)).verts := (normalAnyAb _).agroup
  ⟨s,normLinear (poolAxis_card H s) (Pi.single i x)⟩

def poolSeedSet : Set (RawSortedPoint (poolProductCode H)) :=
  Set.range (fun p : Σ i : I, Σ s : P.sorts, ((H i).carrier s).verts => poolTaggedPoint H p.1 p.2.1 p.2.2)

theorem poolSeedSet_card (hb : ℵ₀ ≤ b) (hI : Cardinal.mk I ≤ b) [Countable P.sorts] :
    Cardinal.mk (poolSeedSet H) ≤ b := by
  have hS : Cardinal.mk P.sorts ≤ b := Cardinal.mk_le_aleph0.trans hb
  let e (p : Σ i : I, Σ s : P.sorts, ((H i).carrier s).verts) : Slot b × Slot b × Slot b :=
    (toOrdinalSlots hI p.1,toOrdinalSlots hS p.2.1,p.2.2.val)
  have he : Function.Injective e := by
    intro x y h
    obtain ⟨i,s,x⟩ := x
    obtain ⟨j,t,y⟩ := y
    have hij := (toOrdinalSlots hI).injective (congrArg Prod.fst h)
    change i = j at hij
    subst j
    have hs := (toOrdinalSlots hS).injective (congrArg (fun p => p.2.1) h)
    change s = t at hs
    subst t
    exact congrArg (fun z => (⟨i,s,z⟩ : Σ i : I, Σ s : P.sorts, ((H i).carrier s).verts))
      (Subtype.ext (congrArg (fun p => p.2.2) h))
  exact Cardinal.mk_range_le.trans ((Cardinal.mk_le_of_injective he).trans
    (slot_card_pair hb (Cardinal.mk_ord_toType b).le
      (slot_card_pair hb (Cardinal.mk_ord_toType b).le (Cardinal.mk_ord_toType b).le)))

/-- The literal normalized injection into one component of the actual product
is pure. Its retraction is the same coordinate projection after inverse normalization. -/
theorem pool_normalized_single_pure (i : I) (s : P.sorts) :
    letI : AddCommGroup (normalAnyAb (poolAxis_card H s)).verts := (normalAnyAb _).agroup
    PureAddEmbedding (((normLinear (poolAxis_card H s)).toLinearMap.comp
      (LinearMap.single ℤ (fun j => ((H j).carrier s).verts) i)).toAddMonoidHom) := by
  let _ : AddCommGroup (normalAnyAb (poolAxis_card H s)).verts := (normalAnyAb _).agroup
  let e := (normLinear (poolAxis_card H s)).toLinearMap.comp
    (LinearMap.single ℤ (fun j => ((H j).carrier s).verts) i)
  let inv := ((LinearMap.proj (R:=ℤ) (φ:=fun j => ((H j).carrier s).verts) i).comp
    (normLinear (poolAxis_card H s)).symm.toLinearMap).toAddMonoidHom
  change PureAddEmbedding e.toAddMonoidHom
  apply pureAddEmbedding_with_leftInverse e.toAddMonoidHom inv
  intro x
  change (normLinear (poolAxis_card H s)).symm (normLinear (poolAxis_card H s)
    (Pi.single (M:=fun k => ((H k).carrier s).verts) i x)) i = x
  simp only [LinearEquiv.symm_apply_apply,Pi.single_eq_same]

end Pool

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

section Pool
variable {P : SortedOperationSignature.{u}} {b : Cardinal.{u}} {I : Type u} (H : I → SortedAddCode P b)
local instance purePoolFactorGroupRec (i : I) (s : P.sorts) : AddCommGroup ((H i).carrier s).verts := ((H i).carrier s).agroup

def poolDefault [Nonempty P.sorts] : RawSortedPoint (poolProductCode H) :=
  let s := Classical.choice (inferInstance : Nonempty P.sorts)
  letI := ((poolProductCode H).carrier s).agroup
  ⟨s,0⟩

def poolSortedPureHost (hb : ℵ₀ ≤ b) (hI : Cardinal.mk I ≤ b)
    [Countable P.sorts] [Countable P.Sym] [Nonempty P.sorts] : SortedAddCode P b :=
  normalizedGeneratedCode hb (poolProductCode H) (poolDefault H) (poolSeedSet H) (poolSeedSet_card H hb hI)

theorem poolSortedPureHost_receives (hb : ℵ₀ ≤ b) (hI : Cardinal.mk I ≤ b)
    [Countable P.sorts] [Countable P.Sym] [Nonempty P.sorts] (i : I) :
    SortedPureReceives (H i) (poolSortedPureHost H hb hI) := by
  let : ∀ s, AddCommGroup (normalAnyAb (poolAxis_card H s)).verts := fun s => (normalAnyAb _).agroup
  let : ∀ s, AddCommGroup ((poolProductCode H).carrier s).verts := fun s => ((poolProductCode H).carrier s).agroup
  let e (s : P.sorts) := (normLinear (poolAxis_card H s)).toLinearMap.comp
    (LinearMap.single ℤ (fun i => ((H i).carrier s).verts) i)
  have hp (s : P.sorts) : PureAddEmbedding (e s).toAddMonoidHom :=
    pool_normalized_single_pure H i s
  have hm (f : P.Sym) (x : ∀ j, ((H i).carrier (P.input f j)).verts) :
      (poolProductCode H).operate f (fun j => e (P.input f j) (x j)) =
        e (P.output f) ((H i).operate f x) := by
    change normLinear (poolAxis_card H (P.output f)) (poolOperation H f (fun j =>
      (normLinear (poolAxis_card H (P.input f j))).symm
        (normLinear (poolAxis_card H (P.input f j)) (Pi.single (M:=fun l => ((H l).carrier (P.input f j)).verts) i (x j))))) = _
    simp only [LinearEquiv.symm_apply_apply,pool_single_matches]
    rfl
  apply pure_guest_into_generated_code hb (poolProductCode H) (poolDefault H) (poolSeedSet H) (poolSeedSet_card H hb hI)
    (H i) e hp hm
  intro s x
  exact ⟨⟨i,s,x⟩,rfl⟩
end Pool

theorem SortedPureReceives.comp {P : SortedOperationSignature.{u}} {a b c : Cardinal.{u}}
    {A : SortedAddCode P a} {B : SortedAddCode P b} {C : SortedAddCode P c}
    (h2 : SortedPureReceives B C) (h1 : SortedPureReceives A B) : SortedPureReceives A C := by
  let : ∀ s, AddCommGroup (A.carrier s).verts := fun s => (A.carrier s).agroup
  let : ∀ s, AddCommGroup (B.carrier s).verts := fun s => (B.carrier s).agroup
  let : ∀ s, AddCommGroup (C.carrier s).verts := fun s => (C.carrier s).agroup
  obtain ⟨e,he,hm⟩ := h1
  obtain ⟨f,hf,hn⟩ := h2
  refine ⟨fun s => (f s).comp (e s),fun s => (hf s).comp (he s),fun g x => ?_⟩
  change C.operate g (fun i => f (P.input g i) (e (P.input g i) (x i))) =
    f (P.output g) (e (P.output g) (A.operate g x))
  rw [hn,hm]

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

abbrev tensorInputSort (r : ℕ) := ULift.{u} (Fin r)
abbrev tensorOutputSort := PUnit.{u+1}

abbrev multiTensorSignature (r : ℕ) (hr : 0 < r) : SortedOperationSignature.{u} where
  sorts := ULift.{u} (Fin r) ⊕ PUnit.{u+1}
  Sym := PUnit.{u+1}
  arity := fun _ => r
  positive := fun _ => hr
  input := fun _ i => .inl ⟨i⟩
  output := fun _ => .inr PUnit.unit

end
end IU.Root.Ch17.JointGroups

end

#print axioms IU.Root.Ch17.JointGroups.generatedSortGroup_card
#print axioms IU.Root.Ch17.JointGroups.generatedSortedOp
#print axioms IU.Root.Ch17.JointGroups.poolSortedPureHost_receives
