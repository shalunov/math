import ShuttleSequenceWorld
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

theorem seek_at (M : Presentation O) (h : O.valid p) :
    Seek V M.edges p a y ↔ InName O p a y := by
  constructor
  · rintro ⟨_,b,t,_,e,u,k⟩
    exact ⟨b,⟨t,(M.edge _ _).mp e,u⟩,(match_iff M h).mp k⟩
  rintro ⟨b,⟨t,r,u⟩,k⟩
  exact ⟨_,b,t,rfl,(M.edge _ _).mpr r,u,(match_iff M h).mpr k⟩

theorem seek_forward (M : Presentation O)
    (n : ¬∃ q, Refines O q p ∧ Breaks V M.edges q x y) :
    IU11121.Forcing.Forward O (Bisim V M.edges) p x y := by
  rintro q a l ⟨t,k,b⟩
  by_cases s : ∃ r, V.atPair M.edges r q ∧ Seek V M.edges r a y
  · obtain ⟨r,w,_,c,j,_,f,g,m⟩ := s
    exact ⟨r,c,(M.edge _ _).mp w,⟨_,(M.edge _ _).mp f,g⟩,m⟩
  exact False.elim (n ⟨_,l,_,a,t,rfl,(M.edge _ _).mpr k,b,fun _ i w => s ⟨_,i,w⟩⟩)

theorem seek_split (M : Presentation O) (x y : V.obj) (h : O.valid p) :
    ∃ q, Refines O q p ∧ Fork V M.edges q x y := by
  by_cases a : ∃ q, Refines O q p ∧ Breaks V M.edges q x y
  · obtain ⟨_,l,t⟩ := a
    exact ⟨_,l,.inr (.inl t)⟩
  by_cases b : ∃ q, Refines O q p ∧ Breaks V M.edges q y x
  · obtain ⟨_,l,t⟩ := b
    exact ⟨_,l,.inr (.inr t)⟩
  exact ⟨_,self h,.inl (IU11121.Extension.close M h (seek_forward M a) (seek_forward M b))⟩

theorem seek_decision (M : Presentation O) (x y : V.obj) (h : O.valid p) :
    ∃ q, Refines O q p ∧ Test V M.edges q x y := by
  by_cases a : ∃ q, Refines O q p ∧ Seek V M.edges q x y
  · obtain ⟨_,l,t⟩ := a
    exact ⟨_,l,.inl t⟩
  exact ⟨_,self h,.inr fun _ u w => a ⟨_,(M.edge _ _).mp u,w⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
