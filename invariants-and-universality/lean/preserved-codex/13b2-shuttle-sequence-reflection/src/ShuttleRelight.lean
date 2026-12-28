import ShuttleTranspose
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

theorem Renames.forward (r : Renames V X L K Y L' K' g)
    (a : V.mem i X) (b : V.mem j Y) (m : V.atPair g i j)
    (q : V.mem t (C V)) (z : Lit V X L K t i) : Lit V Y L' K' t j := by
  obtain ⟨D,F,w,e,l⟩ := z
  obtain ⟨D',sub,d⟩ := r.copy D
  obtain ⟨F',_,v⟩ := r.copy F
  refine ⟨D',F',⟨⟨sub,?_⟩,?_⟩,(d _ _ a b m).mp e,(v _ _ a b m).mp l⟩
  · intro x y u p t₀
    have x₀ := sub _ u
    obtain ⟨i',h,s⟩ := r.onto _ x₀
    obtain ⟨j',k,n⟩ := r.onto _ p
    exact (d _ _ k p n).mp (w.1.2 _ _ ((d _ _ h x₀ s).mpr u) k
      ((r.edge _ _ _ _ h k x₀ p s n).mpr t₀))
  intro x u
  have x₀ := sub _ u
  obtain ⟨i',h,s⟩ := r.onto _ x₀
  rw [←v _ _ h x₀ s,w.2 _ ((d _ _ h x₀ s).mpr u)]
  refine and_congr (not_congr (exists_congr fun n => and_congr_right fun p =>
    r.bit _ _ _ h x₀ ((V.laws.power_spec _ _).mp q _ p) s)) (not_congr ?_)
  constructor
  · rintro ⟨j',k,y,p⟩
    obtain ⟨y',o,n⟩ := r.total _ k
    exact ⟨_,o,(r.edge _ _ _ _ h k x₀ o s n).mp y,(v _ _ k o n).mp p⟩
  rintro ⟨y',o,y,p⟩
  obtain ⟨j',k,n⟩ := r.onto _ o
  exact ⟨_,k,(r.edge _ _ _ _ h k x₀ o s n).mpr y,(v _ _ k o n).mpr p⟩

theorem Renames.read (r : Renames V X L K Y L' K' g)
    (a : V.mem i X) (b : V.mem j Y) (m : V.atPair g i j)
    (q : V.mem t (C V)) : Lit V X L K t i ↔ Lit V Y L' K' t j := by
  obtain ⟨_,s,d⟩ := r.transpose
  exact ⟨r.forward a b m q,s.forward b a ((d _ _ a b).mpr m) q⟩

end IU13B2.Dyadic.InternalTree.Loom
