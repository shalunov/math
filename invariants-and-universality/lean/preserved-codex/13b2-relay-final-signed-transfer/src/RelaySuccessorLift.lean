import RelayStarting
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

def followsAt (V : ZFCModel.{0}) (A U f Q R L p : V.obj) (G J : Set V.obj) :=
  LocalFilter V R L A J ∧ segment V J Q = Reading.Trace V A G ∧ p ∈ J ∧
  LocalFilter V (V.app f R) (V.app f L) U (ownFilter V A f J) ∧
  segment V (ownFilter V A f J) (V.app f Q) = ownFilter V A f G ∧
  V.app f p ∈ ownFilter V A f J

def liftsAt (V : ZFCModel.{0}) (A U f Q R L a p : V.obj) (G : Set V.obj)
    {E : ZFCModel.{0}} (e : Inclusion V E) (G₀ : E.obj) (W : Stock E) (t z : E.obj) :=
  (tripleOrder W).valid z ∧ ∀ F, Generic (tripleOrder W) F → z ∈ F →
    let J := raisedFilter V A R L a G E (localValue e G₀ f) (filtered E t F)
    followsAt V A U f Q R L p G J ∧
    ∀ W₀ : ZFCModel.{0}, ∀ j : Inclusion E W₀, ∀ d : Inclusion V W₀,
      (∀ x, j.j (e.j x) = d.j x) → ∀ B, Visible j B F → ∃ Z, Visible d Z (ownFilter V A f J)

theorem PrefixView.successor_lift [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (o : Mounted s₁ N₀ Y₀ U₀ S₀) (j : Classical.choose ciDenseHere ∈ l)
    (b : Classical.choose ciCompatible ∈ l) (j' : Classical.choose ciLastValid ∈ l)
    (m : ∀ φ ∈ sheetRequests, φ ∈ forms) (n : ∀ φ ∈ asks ciForkSet, φ ∈ forms)
    (d : ∀ φ ∈ asks (ciEntry 1 2 0), φ ∈ forms)
    (i : V.mem P A) (y : V.mem R A)
    (p₀ : V.mem p A) (p₁ : V.mem p R) (x₀ : V.mem x A)
    (pr : Bank13B2.Prefix V p a x) (g : x ∈ G)
    (l₀ : jointMasters E (readDomain e D G₀)) (W : Stock E) :
    ∃ t z, liftsAt V A U f Q R L a p G e G₀ W t z := by
  obtain ⟨X,P',Q',S',t,r,h,w,_,_,_,u,c,k'⟩ := l₀.2 W
  obtain ⟨v',i',k⟩ := v.starts o j' d p₀ p₁ x₀ pr g h w u c
  obtain ⟨_,_,_,_,rfl,_⟩ := (u.points _).mp i'
  obtain ⟨_,_,_,_,_,l',a'⟩ := k' _ _ i'
  refine ⟨t,_,l'.2.2.2.1.1,?_⟩
  intro F f' m'
  obtain ⟨x',g',h'⟩ := a' F f' m'
  obtain ⟨a₀,r₀,i₀,e₀⟩ := v.raise_filter o j b m n i y l₀.1.2.2.1.1.toBasis h w u g'
  have p' : p ∈ raisedFilter V A R L a G E (localValue e G₀ f) (filtered E t F) := by
    rcases k with k|⟨_,z,q,r⟩
    · exact (show p ∈ segment V _ Q from r₀.symm ▸ k.1).1
    exact ⟨p₀,p₁,p,⟨p₀,p₁,x,_,x₀,z,pr,q,g,r.symm ▸ x'⟩,(cut_order s₁.it.orderOn s₁.right).refl _ p₁⟩
  refine ⟨⟨a₀,r₀,p',i₀,e₀,(own_iff v.w.c p₀).mpr p'⟩,?_⟩
  intro W₀ j d eq B t'
  obtain ⟨_,z⟩ := h' _ _ _ t'
  exact v.next_visible j d eq z

end IU13B2.Dyadic.InternalTree.Loom
