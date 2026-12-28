import WeftPairBack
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

theorem down_back (H : Frame V δ X Y A f L K π) (e : Inclusion V E) (m : V.mem p X) (v : V.mem d Y) :
    descends E (e.j δ) (e.j p) (e.j d) ↔ descends V δ p d := by
  obtain ⟨α,i,_,_,rfl⟩ := (H.slots _).mp m
  obtain ⟨γ,j,_,_,rfl⟩ := (H.inputs _).mp v
  rw [e.ordered,e.ordered,down_pairs,down_pairs,e.mem]
  exact or_congr ⟨e.inj _ _,congrArg e.j⟩ Iff.rfl

theorem wire_back (H : Frame V δ X Y A f L K π) (e : Inclusion V E) (z o w i j : V.obj) :
    socketWire E (e.j δ) (e.j X) (e.j Y) (e.j z) (e.j o) (e.j w) (e.j i) (e.j j) ↔
    socketWire V δ X Y z o w i j := by
  have q := eq_pair_back e
  constructor
  · rintro (⟨p,d,t,m,l,a,b,c,u⟩|⟨p,d,t,m,l,c,b,u⟩|⟨p,m,b,u⟩)
    · obtain ⟨_,m',rfl⟩ := (e.members _ _).mp m
      obtain ⟨_,l',rfl⟩ := (e.members _ _).mp l
      obtain ⟨_,rfl⟩ := right_back e u
      exact .inl ⟨_,_,_,m',l',(down_back H e m' l').mp a,(q _ _ _).mp b,(q _ _ _).mp c,(q _ _ _).mp u⟩
    · obtain ⟨_,m',rfl⟩ := (e.members _ _).mp m
      obtain ⟨_,l',rfl⟩ := (e.members _ _).mp l
      obtain ⟨_,rfl⟩ := right_back e b
      exact .inr (.inl ⟨_,_,_,m',l',(q _ _ _).mp c,(q _ _ _).mp b,(q _ _ _).mp u⟩)
    obtain ⟨_,m',rfl⟩ := (e.members _ _).mp m
    exact .inr (.inr ⟨_,m',(q _ _ _).mp b,(q _ _ _).mp u⟩)
  rintro (⟨p,d,t,m,l,a,b,c,u⟩|⟨p,d,t,m,l,c,b,u⟩|⟨p,m,b,u⟩)
  · exact .inl ⟨_,_,_,(e.mem _ _).mpr m,(e.mem _ _).mpr l,(down_back H e m l).mpr a,
      (q _ _ _).mpr b,(q _ _ _).mpr c,(q _ _ _).mpr u⟩
  · exact .inr (.inl ⟨_,_,_,(e.mem _ _).mpr m,(e.mem _ _).mpr l,
      (q _ _ _).mpr c,(q _ _ _).mpr b,(q _ _ _).mpr u⟩)
  exact .inr (.inr ⟨_,(e.mem _ _).mpr m,(q _ _ _).mpr b,(q _ _ _).mpr u⟩)

end IU13B2.Dyadic.InternalTree.Loom
