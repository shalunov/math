import IU13BRankClockOutcome

namespace IU13B1.RankClock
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

open IU13B1.Clock IU13B2.Dyadic
variable {i₂ i₃ y₀ y₁ y₂ W₀ W₁ W₂ j₀ j₁ f₁ f₂ φ χ l τ ψ σ θ : M.obj}

def Dual (M : ZFCModel.{0}) (κ π F d k r s Q J I A C : M.obj) :=
  ∃ μ B S L T P D η, Ultra M κ μ ∧ Normal M κ μ ∧ Bundle M κ μ T P D η ∧
    (∃ p H U V l₀ r₀, M.mem p D ∧ Root M p ∧ Readouts M D H U V ∧ Arcs M D l₀ r₀ κ H ∧
      Safety.Decides M D η ∧ ReadsOutputs M D l₀ r₀ p H U V ∧
      (∀ I A, Safety.Lifts M D l₀ r₀ p H U V I A η) ∧
      Result M κ F d k r s T D η l₀ r₀ p H U V Q I A ∧
      Result M κ F d k s r T D η l₀ r₀ p H U V J I C) ∧
    Index M F d π κ μ B L ∧ Dictionary M F d κ μ B S ∧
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

variable {P₀ : M.obj}

theorem dual (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (cl : complement M (M.power M.omega) W I)
    (c : M.Card κ) (wk : M.mem M.omega κ)
    (t : M.Product (M.power M.omega) (M.power M.omega) P₀)
    (q : coded_payoff M P₀ I A Q) (z : coded_payoff M P₀ I C J)
    (pos : Outcomes M F d k r s Q) (neg : Outcomes M F d k s r J)
    (a₀ : Arena M κ π F d k r s Q J) :
    Dual M κ π F d k r s Q J I A C := by
  obtain ⟨μ,B,S,L,T,P,D,η,u₀,n,b',_,idx,dict,yes,no,agree,eq⟩ := a₀
  have sub : M.sub M.omegaOne κ := Projection.measurable ⟨c,wk,μ,u₀⟩
  obtain ⟨p,hp,r'⟩ := root b'
  obtain ⟨H,U,V,rd⟩ := readouts M D
  obtain ⟨l₀,r₀,ar⟩ := arcs M D κ H
  exact ⟨μ,B,S,L,T,P,D,η,u₀,n,b',⟨p,H,U,V,l₀,r₀,hp,r',rd,ar,b'.decisions c.1 u₀ n wk,
    reads_outputs ar _ _ _,lifts b' c u₀ wk r' rd ar,
    result b' c u₀ wk r' rd ar w m inj wf cl sub pos t q,
    result b' c u₀ wk r' rd ar w m inj wf cl sub neg t z⟩,
    idx,dict,yes,no,agree,eq⟩

end IU13B1.RankClock
