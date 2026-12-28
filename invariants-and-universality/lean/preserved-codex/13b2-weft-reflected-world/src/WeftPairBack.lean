import WeftFrameOps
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

theorem right_back (e : Inclusion V E) {x y : E.obj} (h : e.j i = E.ordered x y) :
    ∃ t, e.j t = y := by
  have m : E.mem (E.pair x y) (e.j i) := h.symm ▸ (E.laws.pair_spec _ _ _).mpr (.inr rfl)
  obtain ⟨q,_,u⟩ := (e.members _ _).mp m
  have l : E.mem y (e.j q) := u.symm ▸ (E.laws.pair_spec _ _ _).mpr (.inr rfl)
  obtain ⟨t,_,r⟩ := (e.members _ _).mp l
  exact ⟨t,r⟩

theorem eq_pair_back (e : Inclusion V E) (i x y : V.obj) :
    e.j i = E.ordered (e.j x) (e.j y) ↔ i = V.ordered x y := by
  rw [← e.ordered]
  exact ⟨e.inj _ _,congrArg e.j⟩

theorem bit_back (e : Inclusion V E) (m : V.Map f A V.omega) (δ π z o w i n : V.obj) :
    socketBit E (e.j δ) (e.j π) (e.j f) (e.j z) (e.j o) (e.j w) (e.j i) (e.j n) ↔
    socketBit V δ π f z o w i n := by
  have l (p j) : Address E (e.j π) (e.j p) (e.j j) (e.j n) ↔ Address V π p j n := by
    rw [address_iff,address_iff,← e.ordered,e.graph]
  constructor
  · rintro (⟨t,j,b,k,a⟩|⟨t,j,b,k,a⟩)
    · obtain ⟨_,rfl⟩ := right_back e b
      obtain ⟨_,_,_,_,rfl⟩ := pair_origin e m k
      exact .inl ⟨_,_,(eq_pair_back e _ _ _).mp b,(e.graph _ _ _).mp k,(l _ _).mp a⟩
    obtain ⟨_,rfl⟩ := right_back e b
    obtain ⟨_,rfl⟩ := right_back e k
    exact .inr ⟨_,_,(eq_pair_back e _ _ _).mp b,(eq_pair_back e _ _ _).mp k,(l _ _).mp a⟩
  rintro (⟨t,j,b,k,a⟩|⟨t,j,b,k,a⟩)
  · exact .inl ⟨_,_,(eq_pair_back e _ _ _).mpr b,(e.graph _ _ _).mpr k,(l _ _).mpr a⟩
  exact .inr ⟨_,_,(eq_pair_back e _ _ _).mpr b,(eq_pair_back e _ _ _).mpr k,(l _ _).mpr a⟩

end IU13B2.Dyadic.InternalTree.Loom
