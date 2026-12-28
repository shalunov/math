import RelayReadyCut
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

def grows (V : ZFCModel.{0}) (P L A U f : V.obj) :=
  ∀ a Q R, V.mem a A → V.mem a V.omegaTwo → Cut V P a Q → Cut V P (V.succ a) R →
    V.mem (V.app f a) V.omegaOne ∧ V.app f (V.succ a) = V.succ (V.app f a) ∧
    ∀ X Y, Cut V P (V.app f a) X → Cut V P (V.succ (V.app f a)) Y →
    ∀ o : OrderOn V X L, ∀ G, ∀ g : Generic (internalOrder o) G,
    ∀ I, LocalFilter V (V.app f Q) (V.app f L) U I →
    ∀ B, Visible (checkInclusion (Cross.graph o) g) B I →
    ∀ p x, V.mem p A → V.mem p R → Bank13B2.Prefix V p a x → V.app f x ∈ I →
    ∃ r : OrderOn V Y L, ∃ K, ∃ h : Generic (internalOrder r) K,
      segment V K X = G ∧ ∃ J, LocalFilter V R L A J ∧ p ∈ J ∧
        LocalFilter V (V.app f R) (V.app f L) U (ownFilter V A f J) ∧
        segment V (ownFilter V A f J) (V.app f Q) = I ∧
        V.app f p ∈ ownFilter V A f J ∧
        ∃ Z, Visible (checkInclusion (Cross.graph r) h) Z (ownFilter V A f J)

theorem Reindex.successor [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (sys : System V P L T D₀ φ ψ) :
    grows V P L A U f := by
  intro a Q R a₀ i c d
  obtain ⟨_,j,j',r'⟩ := w.shorter a₀ i
  refine ⟨j,r',?_⟩
  intro X Y c' d' o G g I l B z p x m n b y
  obtain ⟨s,_,_,_,_,h⟩ := mount sys i c d
  obtain ⟨s',_,_,_,_,h'⟩ := mount sys j' c' d'
  obtain ⟨v,v₀⟩ := g.nonempty
  obtain ⟨b₀,e₀⟩ := (c' _).mp (g.valid _ v₀)
  obtain ⟨G',u,rfl,_⟩ := lift_given sys.iter j' c' g b₀ (earlier_prefix sys.iter b₀ e₀) v₀
  obtain ⟨W⟩ := stock_exists (s'.world u)
  obtain ⟨_,_,k⟩ := w.visible_lift s h a₀ l z m n b y W
  obtain ⟨_,u',e,_,⟨a',_,p',l',i',m'⟩,t⟩ := through_joint s' u h' W k
  exact ⟨_,_,u',e,_,a',p',l',i'.trans (pulled_filter w.pick.1.c l),m',t⟩

end IU13B2.Dyadic.InternalTree.Loom
