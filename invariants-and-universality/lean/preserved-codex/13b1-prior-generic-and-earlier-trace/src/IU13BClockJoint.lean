import IU13BClockOverlap

namespace IU13B1.Clock
open IU13B1.Views
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}

open IU13B1.Projection IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.Fragment
variable {m Z₀ R₁ X₁ g₀ t₀ Y₀ E₀ ν : M.obj}

open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree
variable {π T₀ ρ s₀ i₀ k₀ p₀ : M.obj}

open IU13B1.Towers IU13B.ModelBT.Wadge.Safety
variable {B₀ V₀ J₀ μ₀ ξ η γ i₁ q₀ z₀ z₁ : M.obj}


variable {F₀ G₀ D₀ H₀ L₀ L N : M.obj}


def Arena (M : ZFCModel.{0}) (κ π F d k r s Q J : M.obj) :=
  ∃ μ B S L T P D η, Ultra M κ μ ∧ Normal M κ μ ∧ Bundle M κ μ T P D η ∧
    Board M κ D η ∧ Index M F d π κ μ B L ∧ Dictionary M F d κ μ B S ∧
    Interprets M F d k r s Q (Supported M F d π κ μ B S L T D η) ∧
    Interprets M F d k s r J (Supported M F d π κ μ B S L T D η) ∧
    (∀ n m z z' p E, M.mem n M.omega → M.mem m M.omega →
      M.mem z T → M.mem z' T → Length M z n → Length M z' m →
      M.sub E D → Rising M p n m →
      ∃ R, M.sub R D ∧ Pullback M κ n m z z' p E R ∧ (M.atPair η z E ↔ M.atPair η z' R)) ∧
    ∀ n m i z z' z'' p q r E R S J, Rising M p n m → Rising M q m i → Rising M r n i →
      Change M q p r → Pullback M κ n m z z' p E R → Pullback M κ m i z' z'' q R S →
      Pullback M κ n i z z'' r E J → ∀ u, Rising M u i κ →
      (M.atPair S z'' u ↔ M.atPair J z'' u)

theorem joint (c : M.Card κ) (wk : M.mem M.omega κ)
    (h' : United M κ π F d k r s Q J) : Arena M κ π F d k r s Q J := by
  obtain ⟨μ,B,S,L,T,P,D,η,u₀,l,b',_,idx,dict,yes,no,agree',_⟩ := h'
  refine ⟨_,_,_,_,_,_,_,_,u₀,l,b',board b' c u₀ l wk,idx,dict,yes,no,?_,?_⟩
  · intro n m z z' p E hn hm hz hz' ln lm se rp
    obtain ⟨R,sr,test⟩ := pullback b' hn hm z hz' rp E
    exact ⟨R,sr,test,agree' _ _ _ _ _ _ _ hn hm hz hz' ln lm se sr rp test⟩
  intro n m i z z' z'' p q r E R S J rp rq rr c' a' b₁ d' u ru
  exact square rp rq rr c' a' b₁ d' ru

end IU13B1.Clock
