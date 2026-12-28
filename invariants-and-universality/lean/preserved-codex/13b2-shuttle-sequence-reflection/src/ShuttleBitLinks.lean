import ShuttleLinkBand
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

variable {K₀ J₀ : V.obj} {t' Y' : E.obj}
variable (b' : NetworkPins V U A f i Z X R K₀ J₀)

theorem NetworkPins.bit (a : NetworkPins V U A f i Z X R K₀ J₀)
    (m : V.mem n V.omega) (d : V.mem q X) : V.atPair R (port V n) q ↔ q = invert V n := by
  apply (a.rel.2 _ _ (a.all.input m) d).trans
  constructor
  · rintro (⟨_,e,k⟩|⟨_,e,_⟩|⟨_,_,_,_,_,_,_,_,_,e,_⟩)
    · obtain rfl := (ordered_inj (M := V) e).2
      exact k
    · exact (zero_ne_two V (ordered_inj (M := V) e).1).elim
    exact (zero_ne_one V (ordered_inj (M := V) e).1).elim
  exact fun k => .inl ⟨n,rfl,k⟩

theorem NetworkPins.dual (a : NetworkPins V U A f i Z X R K₀ J₀)
    (m : V.mem n V.omega) (d : V.mem q X) : V.atPair R (invert V n) q ↔ q = port V n := by
  apply (a.rel.2 _ _ (a.all.flip m) d).trans
  constructor
  · rintro (⟨_,e,_⟩|⟨_,e,k⟩|⟨_,_,_,_,_,_,_,_,_,e,_⟩)
    · exact (zero_ne_two V (ordered_inj (M := V) e).1.symm).elim
    · obtain rfl := (ordered_inj (M := V) e).2
      exact k
    exact (one_ne_two V (ordered_inj (M := V) e).1.symm).elim
  exact fun k => .inr (.inl ⟨n,rfl,k⟩)

theorem NetworkPins.links (a : NetworkPins V U A f i Z X R K₀ J₀)
    (u : V.mem x U) (h : V.mem j A)
    (r : ∀ t, V.atPair f x t ↔ t = description V A L K i) (d : V.mem q X) :
    V.atPair R (mask V x j) q ↔
      (∃ n, V.mem n V.omega ∧ V.atPair K j n ∧ q = port V n) ∨
      (∃ k, V.mem k A ∧ V.atPair L j k ∧ q = mask V x k) := by
  apply (a.rel.2 _ _ (a.all.cell u h) d).trans
  constructor
  · rintro (⟨_,e,_⟩|⟨_,e,_⟩|⟨_,_,_,_,_,_,_,_,rfl,e,_,rfl,rfl,rfl,t,v⟩)
    · exact (zero_ne_one V (ordered_inj (M := V) e).1.symm).elim
    · exact (one_ne_two V (ordered_inj (M := V) e).1).elim
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (ordered_inj (M := V) e).2
    obtain ⟨l,k⟩ := ordered_inj (M := V) ((r _).mp t)
    obtain rfl := (ordered_inj (M := V) l).2
    obtain rfl := (ordered_inj (M := V) k).1
    exact v.imp_right fun ⟨_,_,m,s,rfl,w⟩ => ⟨_,m,s,w⟩
  intro v
  exact .inr (.inr ⟨_,_,_,L,K,_,_,_,rfl,rfl,u,rfl,rfl,rfl,(r _).mpr rfl,
    v.imp_right fun ⟨_,m,s,w⟩ => ⟨_,_,m,s,rfl,w⟩⟩)

end IU13B2.Dyadic.InternalTree.Loom
