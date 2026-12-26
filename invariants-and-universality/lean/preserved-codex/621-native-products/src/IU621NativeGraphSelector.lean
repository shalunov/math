import IU622Union
import IU622Prefix
import IU611Ground

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

open IU16410

universe u
namespace IU621.Native
open IU622
variable {M : Sets.{u}} {mode : IU622.Mode}

private theorem pureZF (z : IU611.ZF M) : IU622.ZF M :=
  { ext := z.ext
    empty := z.empty_spec
    pair := z.pair_spec
    union := z.union_spec
    power := z.power_spec
    infinity := z.infinity
    foundation := z.foundation
    separation := z.separation
    replacement := z.replacement
    application := z.application }

/-- Actual untagged quotient family. The same class appearing in many rows
is one element of S. -/
def Untagged (L : IU622.Data M mode) (S : M.obj) : Prop :=
  ∀ a, M.mem a S ↔ ∃ i x, M.mem i L.κ ∧ M.mem x L.C ∧
    IU622.ClassOf M L.E L.C i x a

theorem untagged_from_D (Z : IU622.ZF M) (L : IU622.Data M mode) :
    ∃ S, Untagged L S := by
  let s : Nat → M.obj := fun _ => L.D
  let e : Env M M.obj := ⟨fun a => push a s⟩
  have d : D e (fun a => ∃ i, M.atPair L.D i a) := by
    apply D.ex
    exact V.atPair Z ⟨2,fun _ => rfl⟩ (last e) ⟨1,fun _ => rfl⟩
  obtain ⟨S,hS⟩ := separate Z s (M.sUnion (M.sUnion L.D)) _ d
  refine ⟨S,fun a => ⟨?_,?_⟩⟩
  · intro ha
    obtain ⟨_,i,hi⟩ := (hS a).mp ha
    obtain ⟨j,x,b,hj,hx,hb,eq⟩ := (L.tagged _).mp hi
    obtain ⟨rfl,rfl⟩ := ord_inj Z eq
    exact ⟨i,x,hj,hx,hb⟩
  · rintro ⟨i,x,hi,hx,hclass⟩
    have entry : M.mem (M.ordered i a) L.D := (L.tagged _).mpr ⟨i,x,a,hi,hx,hclass,rfl⟩
    have pair : M.mem (M.pair i a) (M.ordered i a) := (Z.pair _ _ _).mpr (.inr rfl)
    have mempair : M.mem a (M.pair i a) := (Z.pair _ _ _).mpr (.inr rfl)
    apply (hS a).mpr
    exact ⟨(Z.union _ _).mpr ⟨_,(Z.union _ _).mpr ⟨_,entry,pair⟩,mempair⟩,i,entry⟩

private theorem class_members (Z : IU622.ZF M) (L : IU622.Data M mode)
    {S a : M.obj} (hS : Untagged L S) (ha : M.mem a S) :
    M.sub a L.C ∧ ∃ x, M.mem x a := by
  obtain ⟨i,x,hi,hx,e,he,h⟩ := (hS _).mp ha
  have eq := (value Z L.relations he).2
  exact ⟨fun y hy => ((h y).mp hy).1,
    ⟨x,(h x).mpr ⟨hx,eq.symm ▸ (L.equivalences i hi).1 x hx⟩⟩⟩

def LeastMember (M : Sets.{u}) (f a y : M.obj) : Prop :=
  M.mem y a ∧ ∃ W, M.atPair f a W ∧ ∀ x, M.mem x a → ¬ M.atPair W x y

private theorem least_member_def (Z : IU622.ZF M) {A : Type u} {e : Env M A}
    {f a y : A → M.obj} (hf : V e f) (ha : V e a) (hy : V e y) :
    D e (fun q => LeastMember M (f q) (a q) (y q)) := by
  unfold LeastMember
  apply D.and (hy.mem ha)
  apply D.ex
  apply D.and (V.atPair Z hf.up ha.up (last e))
  apply D.all
  exact ((last e.up).mem ha.up.up).imp
    (V.atPair Z (last e).up (last e.up) hy.up.up).neg

private theorem graph_eval (Z : IU622.ZF M) {f S a W : M.obj}
    (g : IU611.GraphOn M f S) (h : M.atPair f a W) : W = M.app f a := by
  obtain ⟨_,_,eq⟩ := g.1 _ h
  obtain ⟨rfl,e⟩ := ord_inj Z eq
  exact e

/-- The least-member choice is an actual graph on the untagged domain
of the original row classes; no tag, enumeration, or well-order of S is
used. -/
theorem selector_from_class_orders [z : IU611.ZF M] (L : IU622.Data M mode)
    {S : M.obj} (hS : Untagged L S) (orders : IU611.Simultaneous M S) :
    ∃ s, M.Map s S L.C ∧ ∀ a, M.mem a S → M.mem (M.app s a) a := by
  let Z := pureZF z
  obtain ⟨f,hf,words⟩ := orders
  let s := push f (fun _ => S)
  let e : Env M (M.obj × M.obj × M.obj) :=
    ⟨fun v => push v.2.2 (push v.2.1 (push v.1 s))⟩
  let p := fun a y => M.mem a S ∧ LeastMember M f a y
  have dd : D e (fun v => p v.2.1 v.2.2) := by
    exact (V.mem ⟨1,fun _ => rfl⟩ ⟨4,fun _ => rfl⟩).and
      (least_member_def Z ⟨3,fun _ => rfl⟩ ⟨1,fun _ => rfl⟩ ⟨0,fun _ => rfl⟩)
  have bound (a y : M.obj) (h : p a y) : M.mem a S ∧ M.mem y L.C :=
    ⟨h.1,(class_members Z L hS h.1).1 _ h.2.1⟩
  obtain ⟨g,mg,ev⟩ := graph_of Z S L.C s p dd bound (by
    intro a ha
    obtain ⟨T,t,W⟩ := words a ha
    obtain ⟨_,x,hx⟩ := class_members Z L hS ha
    have sub : M.sub a T := t.2.1 _ t.1
    have ne : a ≠ M.empty := fun eq => z.empty_spec x (eq ▸ hx)
    obtain ⟨y,hy,least⟩ := W.2.2.2.2 a sub ne
    refine ⟨y,⟨ha,hy,_,hf.2 a ha,least⟩,?_⟩
    rintro u ⟨_,hu,V,edge,low⟩
    have eq := graph_eval Z hf edge
    subst V
    rcases W.2.2.2.1 u y (sub _ hu) (sub _ hy) with e|uy|yu
    · exact e
    · exact (least u hu uy).elim
    · exact (low y hy yu).elim)
  exact ⟨g,mg,fun a ha => (ev a ha).2.1⟩

/-- The output is exactly the formula in Recipient.GraphSelector. -/
theorem graph_selector_from_original_orders [z : IU611.ZF M] (L : IU622.Data M mode)
    {S : M.obj} (hS : Untagged L S) (orders : IU611.Simultaneous M S) :
    ∃ S' s, (∀ a, M.mem a S' ↔ ∃ i x, M.mem i L.κ ∧ M.mem x L.C ∧
      IU622.ClassOf M L.E L.C i x a) ∧ M.Map s S' L.C ∧
      ∀ a, M.mem a S' → M.mem (M.app s a) a := by
  obtain ⟨s,hm,hmem⟩ := selector_from_class_orders L hS orders
  exact ⟨S,s,hS,hm,hmem⟩

#print axioms untagged_from_D
#print axioms selector_from_class_orders
#print axioms graph_selector_from_original_orders
#check graph_selector_from_original_orders

end IU621.Native
