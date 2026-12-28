import ShuttleDecode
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

theorem ord_onto (e : Inclusion V E) (m : V.Map g X Y) (h : V.Onto g X Y) :
    E.Onto (e.j g) (e.j X) (e.j Y) := by
  intro z b
  obtain ⟨_,q,rfl⟩ := (e.members _ _).mp b
  obtain ⟨_,i,rfl⟩ := h _ q
  exact ⟨_,(e.mem _ _).mpr i,lift_app e m i⟩

theorem old_square (e : Inclusion V E) (d : ordinalSquare V α X R) :
    ordinalSquare E (e.j α) (e.j X) (e.j R) := by
  refine ⟨ordinal_up e d.1,?_,?_,?_⟩
  · intro t
    constructor
    · intro i
      obtain ⟨x,m,rfl⟩ := (e.members _ _).mp i
      obtain ⟨_,_,b,q,rfl⟩ := (d.2.1 _).mp m
      exact ⟨_,_,(e.mem _ _).mpr b,(e.mem _ _).mpr q,e.ordered _ _⟩
    rintro ⟨_,_,a,b,rfl⟩
    obtain ⟨x,m,rfl⟩ := (e.members _ _).mp a
    obtain ⟨y,n,rfl⟩ := (e.members _ _).mp b
    rw [←e.ordered,e.mem]
    exact (d.2.1 _).mpr ⟨_,_,m,n,rfl⟩
  · intro t i
    obtain ⟨x,m,rfl⟩ := (e.members _ _).mp i
    obtain ⟨_,_,b,q,rfl⟩ := d.2.2.1 _ m
    exact ⟨_,_,(e.mem _ _).mpr b,(e.mem _ _).mpr q,e.ordered _ _⟩
  intro x y a b
  obtain ⟨x,m,rfl⟩ := (e.members _ _).mp a
  obtain ⟨y,n,rfl⟩ := (e.members _ _).mp b
  obtain ⟨i,j,i₀,j₀,rfl⟩ := (d.2.1 _).mp m
  obtain ⟨k,l,k₀,l₀,rfl⟩ := (d.2.1 _).mp n
  rw [e.graph,pair_lt d i₀ j₀ k₀ l₀,e.ordered,e.ordered]
  constructor
  · intro w
    refine ⟨_,_,_,_,rfl,rfl,?_⟩
    rw [e.mem,e.mem]
    exact w.imp id (fun h => ⟨congrArg e.j h.1,h.2⟩)
  rintro ⟨_,_,_,_,h,k',q⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := E) h
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := E) k'
  rw [e.mem,e.mem] at q
  exact q.imp id (fun h => ⟨e.inj _ _ h.1,h.2⟩)

end IU13B2.Dyadic.InternalTree.Loom
