import WeftFrame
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

theorem socket_port (a : sockets V X Y A) (m : V.mem p X) :
    V.mem (port V p) A := (a _).mpr (.inl ⟨_,m,rfl⟩)

theorem socket_row (a : sockets V X Y A) (m : V.mem p X) (b : V.mem d Y) :
    V.mem (mask V p d) A := (a _).mpr (.inr (.inl ⟨_,_,m,b,rfl⟩))

theorem socket_neg (a : sockets V X Y A) (m : V.mem d Y) :
    V.mem (invert V d) A := (a _).mpr (.inr (.inr ⟨_,m,rfl⟩))

theorem carrier_up (e : Inclusion V E) (s : sockets V X Y A) :
    sockets E (e.j X) (e.j Y) (e.j A) := by
  have o : e.j V.one = E.one := (e.succ _).trans (congrArg E.succ e.zero)
  have t : e.j V.two = E.two := (e.succ _).trans (congrArg E.succ o)
  intro i
  rw [e.members]
  constructor
  · rintro ⟨x,b,rfl⟩
    rcases (s _).mp b with ⟨p,m,rfl⟩|⟨p,d,m,w,rfl⟩|⟨d,m,rfl⟩
    · exact .inl ⟨_,(e.mem _ _).mpr m,by simp only [port,e.ordered,e.zero]⟩
    · exact .inr (.inl ⟨_,_,(e.mem _ _).mpr m,(e.mem _ _).mpr w,by simp only [mask,e.ordered,o]⟩)
    exact .inr (.inr ⟨_,(e.mem _ _).mpr m,by simp only [invert,e.ordered,t]⟩)
  rintro (⟨p,m,rfl⟩|⟨p,d,m,w,rfl⟩|⟨d,m,rfl⟩)
  · obtain ⟨_,l,rfl⟩ := (e.members _ _).mp m
    exact ⟨_,socket_port s l,by simp only [port,e.ordered,e.zero]⟩
  · obtain ⟨_,l,rfl⟩ := (e.members _ _).mp m
    obtain ⟨_,k,rfl⟩ := (e.members _ _).mp w
    exact ⟨_,socket_row s l k,by simp only [mask,e.ordered,o]⟩
  obtain ⟨_,l,rfl⟩ := (e.members _ _).mp m
  exact ⟨_,socket_neg s l,by simp only [invert,e.ordered,t]⟩

end IU13B2.Dyadic.InternalTree.Loom
