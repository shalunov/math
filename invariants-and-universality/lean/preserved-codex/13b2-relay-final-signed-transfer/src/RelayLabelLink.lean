import RelayViewOffer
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

def usedDigit (V : ZFCModel.{0}) (a f n : V.obj) :=
  ∃ x, V.mem x a ∧ V.atPair f x n

theorem ciUsed : codesIn (fun V _ r => usedDigit V (r 0) (r 1) (r 2)) :=
  ciBex 0 (ciEntry 2 0 3)

noncomputable def footprint : List Formula :=
  [(ciEq 0 1).choose, (ciMem 0 1).choose, (ciOrdered 0 1 2).choose, (ciEntry 0 1 2).choose,
   (ciInjection 0 1 2).choose,ciUsed.choose,(ciDomain 0 1).choose,(ciFunctional 0).choose,(ciSub 0 1).choose,(ciGraph 1 1 0).choose]

structure LabelLink (V : ZFCModel.{0}) (H : V.obj) (r : V.obj → V.obj → Prop) : Prop where
  trans : V.isTrans H
  covers : ∀ {x}, V.mem x H → ∃ y, r x y
  single : ∀ {x u v}, r x u → r x v → u = v
  member : ∀ {x u y v}, r x u → r y v → (V.mem x y ↔ V.mem u v)
  pair : ∀ {x u y v z w}, r x u → r y v → r z w → x = V.ordered y z → u = V.ordered v w
  edge : ∀ {x u y v z w}, r x u → r y v → r z w → V.atPair x y z → V.atPair u v w
  inject : ∀ {f g x u}, r f g → r x u → V.Map f x V.omega → V.InjOn f x →
    V.Map g u V.omega ∧ V.InjOn g u
  used : ∀ {x u f g n}, r x u → r f g → V.mem n V.omega → usedDigit V u g n → usedDigit V x f n
  domain : ∀ {x u f g}, r x u → r f g → (∀ i, V.mem i x ↔ Has V f i) →
    ∀ i, V.mem i u ↔ Has V g i
  unique : ∀ {x u}, r x u → (∀ i j k, V.atPair x i j → V.atPair x i k → j = k) →
    ∀ i j k, V.atPair u i j → V.atPair u i k → j = k
  subset : ∀ {x u}, r x u → V.sub x V.omega → V.sub u V.omega
  graph : ∀ {x u X Y}, r x u → r X Y → (∀ t, V.mem t x → ∃ i j, V.mem i X ∧ V.mem j X ∧ t = V.ordered i j) →
    ∀ t, V.mem t u → ∃ i j, V.mem i Y ∧ V.mem j Y ∧ t = V.ordered i j
  digit : ∀ {n}, V.mem n V.omega → r n n

theorem LabelLink.real {r : V.obj → V.obj → Prop} (h : LabelLink V H r)
    (u : r x y) (a : V.mem x (C V)) : x = y := by
  have b : V.mem y (C V) := (V.laws.power_spec _ _).mpr (h.subset u ((V.laws.power_spec _ _).mp a))
  apply V.laws.ext
  intro i
  exact ⟨fun m => (h.member (h.digit ((V.laws.power_spec _ _).mp a _ m)) u).mp m,
    fun m => (h.member (h.digit ((V.laws.power_spec _ _).mp b _ m)) u).mpr m⟩

theorem LabelLink.countable {r : V.obj → V.obj → Prop} (h : LabelLink V H r)
    (u : r x y) (a : V.mem x H) (b : V.mem f H) (m : V.Map f x V.omega) (z : V.InjOn f x) :
    ∀ i, V.mem i y ↔ ∃ t, V.mem t x ∧ r t i := by
  obtain ⟨g,p⟩ := h.covers b
  obtain ⟨l,k⟩ := h.inject p u m z
  intro i
  constructor
  · intro v
    obtain ⟨n,d⟩ := l.2 _ v
    obtain ⟨t,e,j⟩ := h.used u p n ⟨_,v,d⟩
    obtain ⟨q,w⟩ := h.covers (h.trans _ a _ e)
    have eq := k _ _ ((h.member w u).mp e) v (map_at l (h.edge p w (h.digit n) j))
    exact ⟨_,e,eq ▸ w⟩
  rintro ⟨_,e,j⟩
  exact (h.member j u).mp e

end IU13B2.Dyadic.InternalTree.Loom
