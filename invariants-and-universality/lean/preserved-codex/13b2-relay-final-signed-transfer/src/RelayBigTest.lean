import RelayLocalTest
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
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

theorem assignment_equiv (h : SetAlgebra V H) (sub : allSubsets V H)
    (o : V.mem (C V) H) :
    innerAssignment V H V.omega V.empty (C V) p ↔ Valid V p := by
  constructor
  · rintro ⟨a,b,⟨_,_,⟨f,_,z⟩,d⟩,w⟩
    exact ⟨a,b,⟨_,⟨f,z⟩,d⟩,w⟩
  rintro ⟨a,b,⟨A,⟨f,n,z⟩,d⟩,w⟩
  have j : V.mem A H := by
    apply sub _ o
    intro x i
    obtain ⟨_,t⟩ := (d _).mp i
    obtain ⟨_,_,k,_,u⟩ := a _ t
    exact (ordered_inj (M := V) u).1.symm ▸ k
  obtain ⟨_,i,r⟩ := h.product j (down_tower h.trans (n := 0) o)
  refine ⟨a,b,⟨_,j,⟨_,sub _ i f ?_,n,z⟩,d⟩,w⟩
  intro t s
  obtain ⟨_,k,rfl⟩ := n.1 _ s
  exact (product_entry r _ _).mpr ⟨k,(n.2 _ k).1⟩

theorem full_valid (W : Stock V) (h : SetAlgebra V H) (sub : allSubsets V H)
    (o : V.mem (C V) H) (i : V.mem z H) :
    validHere V H V.omega V.empty (C V) z ↔ Triple W z := by
  have c : Portion V H (C V) (C V) :=
    fun x => ⟨fun j => ⟨h.trans _ o _ j,j⟩,And.right⟩
  have d := down_tower h.trans (n := 0) o
  constructor
  · rintro ⟨_,_,_,_,_,b,_,j,rfl,rfl,t,⟨a,y⟩,⟨e,k⟩,u,v⟩
    exact (triple_iff W _ _ _).mpr ⟨(assignment_equiv h sub o).mp t,
      ⟨(W.stemsets _).mpr ⟨(same_tags W h.trans c b).mp a,(ambient_finite h sub d b).mp y⟩,
      (W.handsets _).mpr ⟨e,(ambient_finite h sub d j).mp k⟩,u⟩,v _ _ rfl⟩
  rintro ⟨p,x,y,n,q,rfl⟩
  obtain ⟨s,J,⟨a,e,u⟩,rfl⟩ := split_stock W n
  obtain ⟨m,x⟩ := Fragment.components h.trans i
  obtain ⟨b,j⟩ := Fragment.components h.trans x
  obtain ⟨a',v⟩ := (W.stemsets _).mp a
  obtain ⟨e',k⟩ := (W.handsets _).mp e
  refine ⟨_,m,_,x,_,b,_,j,rfl,rfl,(assignment_equiv h sub o).mpr y,
    ⟨(same_tags W h.trans c b).mpr a',(ambient_finite h sub d b).mpr v⟩,
    ⟨e',(ambient_finite h sub d j).mpr k⟩,u,?_⟩
  obtain ⟨_,_,l,n⟩ := q
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) l
  intro _ _ w
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) w
  exact n

end IU13B2.Dyadic.InternalTree.Loom
