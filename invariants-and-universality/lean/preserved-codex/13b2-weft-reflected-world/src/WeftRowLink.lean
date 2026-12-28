import WeftSectionValue
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}

theorem row_link_old (e : Inclusion V E) (d : Grid V π) (K z i j : V.obj) :
    rowLink E (e.j π) (e.j K) (e.j z) (e.j i) (e.j j) ↔ rowLink V π K z i j := by
  have a (u) : Address E (e.j π) (e.j z) (e.j j) (e.j u) ↔ Address V π z j u := by
    rw [address_iff,address_iff,←e.ordered,e.graph]
  constructor
  · rintro ⟨n,l,b⟩
    obtain ⟨_,_,_,_,rfl⟩ := pair_origin e d.choose_spec.2.1 (address_iff.mp b)
    exact ⟨_,(e.graph _ _ _).mp l,(a _).mp b⟩
  rintro ⟨n,l,b⟩
  exact ⟨_,(e.graph _ _ _).mpr l,(a _).mpr b⟩

theorem pinned_old (e : Inclusion V E) (d : Grid V π) (K z x i : V.obj) :
    pinned E (e.j π) (e.j K) (e.j z) (e.j x) (e.j i) ↔ pinned V π K z x i := by
  constructor
  · rintro ⟨j,m,w⟩
    obtain ⟨_,b,rfl⟩ := (e.members _ _).mp m
    exact ⟨_,b,(row_link_old e d _ _ _ _).mp w⟩
  rintro ⟨j,m,w⟩
  exact ⟨_,(e.mem _ _).mpr m,(row_link_old e d _ _ _ _).mpr w⟩

theorem relation_lift (e : Inclusion V E) {α : V.obj → V.obj → Prop}
    {γ : E.obj → E.obj → Prop} (r : V.Rel X Y L α)
    (w : ∀ i j, γ (e.j i) (e.j j) ↔ α i j) :
    E.Rel (e.j X) (e.j Y) (e.j L) γ := by
  constructor
  · intro t h
    obtain ⟨u,m,rfl⟩ := (e.members _ _).mp h
    obtain ⟨i,j,b,c,rfl⟩ := r.1 _ m
    exact ⟨_,_,(e.mem _ _).mpr b,(e.mem _ _).mpr c,e.ordered _ _⟩
  intro i j a b
  obtain ⟨_,u,rfl⟩ := (e.members _ _).mp a
  obtain ⟨_,v,rfl⟩ := (e.members _ _).mp b
  exact (e.graph _ _ _).trans ((r.2 _ _ u v).trans (w _ _).symm)

end IU13B2.Dyadic.InternalTree.Loom
