module
public import HolyOrdinalCopyExact

@[expose] public section
open scoped Classical Cardinal
open Ordinal Order
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def holyLeft {A B : Type u} (a : A) : A ⊕ₗ B := toLex (Sum.inl a)
def holyRight {A B : Type u} (b : B) : A ⊕ₗ B := toLex (Sum.inr b)

theorem holyLeft_lt_holyRight {A B : Type u} [LT A] [LT B] (a : A) (b : B) :
    holyLeft a < holyRight b :=
  Sum.Lex.inl_lt_inr a b

theorem holyLeft_injective {A B : Type u} : Function.Injective (@holyLeft A B) :=
  fun _ _ h => Sum.inl.inj h

theorem holyRight_injective {A B : Type u} : Function.Injective (@holyRight A B) :=
  fun _ _ h => Sum.inr.inj h

theorem holyLeft_strictMono {A B : Type u} [Preorder A] [Preorder B] :
    StrictMono (@holyLeft A B) :=
  fun _ _ h => Sum.Lex.inl_lt_inl_iff.mpr h

theorem holyRight_strictMono {A B : Type u} [Preorder A] [Preorder B] :
    StrictMono (@holyRight A B) :=
  fun _ _ h => Sum.Lex.inr_lt_inr_iff.mpr h

def holyBipartite {A B : Type u} (F : A → B → Prop) : SimpleGraph (A ⊕ₗ B) where
  Adj x y := match ofLex x, ofLex y with
    | .inl a,.inr b => F a b
    | .inr b,.inl a => F a b
    | _,_ => False
  symm := ⟨by rintro (a|b) (c|d) h <;> exact h⟩
  loopless := ⟨by rintro (a|b) <;> exact id⟩

theorem holyBipartite_left_neighbors {A B : Type u} (F : A → B → Prop) (a : A) :
    (holyBipartite F).neighborSet (holyLeft a) = holyRight '' {b | F a b} := by
  ext v
  rcases v with v|v
  · change False ↔ _
    exact ⟨False.elim,fun ⟨x,_,h⟩ => by
      change (Sum.inr x : A ⊕ B) = Sum.inl v at h
      cases h⟩
  · change F a v ↔ _
    constructor
    · intro hv
      exact ⟨v,hv,rfl⟩
    · rintro ⟨x,hx,h⟩
      change (Sum.inr x : A ⊕ B) = Sum.inr v at h
      cases h
      exact hx

theorem holyBipartite_right_neighbors {A B : Type u} (F : A → B → Prop) (b : B) :
    (holyBipartite F).neighborSet (holyRight b) = holyLeft '' {a | F a b} := by
  ext v
  rcases v with v|v
  · change F v b ↔ _
    constructor
    · intro hv
      exact ⟨v,hv,rfl⟩
    · rintro ⟨x,hx,h⟩
      change (Sum.inl x : A ⊕ B) = Sum.inl v at h
      cases h
      exact hx
  · change False ↔ _
    exact ⟨False.elim,fun ⟨x,_,h⟩ => by
      change (Sum.inl x : A ⊕ B) = Sum.inr v at h
      cases h⟩

theorem holy_type_range_strictMono {A B : Type u} [LinearOrder A] [LinearOrder B]
    [WellFoundedLT A] [WellFoundedLT B] {f : A → B} (h : StrictMono f) :
    typeLT (Set.range f) = typeLT A := by
  let g (x : A) : Set.range f := ⟨f x,⟨x,rfl⟩⟩
  have hg : StrictMono g := fun _ _ hx => h hx
  have hs : Function.Surjective g := by rintro ⟨x,⟨a,rfl⟩⟩; exact ⟨a,rfl⟩
  exact Ordinal.type_eq.mpr ⟨(StrictMono.orderIsoOfSurjective g hg hs).symm.toRelIsoLT⟩

theorem holy_type_image_strictMono {A B : Type u} [LinearOrder A] [LinearOrder B]
    [WellFoundedLT A] [WellFoundedLT B] {f : A → B} (h : StrictMono f) (S : Set A) :
    typeLT (f '' S : Set B) = typeLT S := by
  have hh : f '' S = Set.range (fun x : S => f x.val) := by
    ext y
    exact ⟨fun ⟨x,hx,hxy⟩ => ⟨⟨x,hx⟩,hxy⟩,fun ⟨x,hx⟩ => ⟨x.val,x.property,hx⟩⟩
  rw [hh]
  exact holy_type_range_strictMono (fun _ _ hxy => h hxy)

theorem holy_image_insert {A B : Type u} (f : A → B) (x : A) (S : Set A) :
    f '' (insert x S) = insert (f x) (f '' S) := Set.image_insert_eq

theorem holy_neighbor_type_le_of_right {A B : Type u} [LinearOrder A] [LinearOrder B]
    [WellFoundedLT A] [WellFoundedLT B] (F : A → B → Prop) (a : A) :
    typeLT ((holyBipartite F).neighborSet (holyLeft a)) ≤ typeLT B := by
  rw [holyBipartite_left_neighbors,holy_type_image_strictMono holyRight_strictMono]
  exact (RelEmbedding.ofMonotone (r := (· < ·)) (s := (· < ·))
    (fun y : {b | F a b} => y.val) (fun _ _ hy => hy)).ordinal_type_le

theorem holy_type_set_congr {V : Type u} [LinearOrder V] [WellFoundedLT V] {S T : Set V}
    (h : S = T) : typeLT S = typeLT T := congrArg (fun Z : Set V => typeLT Z) h

#print axioms holy_neighbor_type_le_of_right
end
end IU.Root.Ch17.JointGroups
