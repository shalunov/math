module
public import JointGroupsFinitaryClosureBoundExact

@[expose] public section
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

#print axioms generatedSortGroup_card
#print axioms generatedSortedOp
end
end IU.Root.Ch17.JointGroups
