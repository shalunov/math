import IU4102DisplacedWindows
import IU4102CrossRows
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {D₀ D₁ T₀ T₁ m₀ m₁ n₀ n₁ r₀ r₁ b₀ b₁ U₂ U₃ : V}
variable {z₀ i₁ i₂ i₃ N : V}
variable {J₀ J₁ J₂ J₃ I₀ I₁ I₂ S₀ S₁ S₂ D₂ D₃ Y₀ Y₁ Y₂ Y₃ x₀ x₁ x₂ x₃
  y₀ y₁ y₂ y₃ w₀ w₁ w₂ z₁ z₂ z₃ X₀ X₁ X₂ G₀ G₁ G₂ H₂ G₃ a₀ a₁ a₂ f₀ f₁ f₂ f₃
  c₂ c₃ c₄ c₅ p₂ p₃ p₄ p₅ q₂ q₃ q₄ q₅ e₂ e₃ e₄ e₅ g₀ g₁ g₂ u₀ u₁ u₂ t₀ t₁ t₂
  h₀ h₁ h₂ j₀ j₁ j₂ l₀ l₁ l₂ k₀ k₁ k₂ m₂ n₂ b₂ d₀ d₁ d₂ r₂ : V}
variable {priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop}
variable {u₃ s s₀ s₁ s₂ i₀ j₃ a₃ b₃ d₃ V₂ V₃ V₄ G₄ H₃ Z₀ Z₁ Z₂ Z₃ N₀ N₁ N₂ N₃ R₀ R₁ R₂ M₀ M₁ M₂ : V}

variable {c₀' c₁' p₀' p₁' q₀' q₁' e₀' e₁' : V}

theorem RowRespects.row {P Q : V → V → Prop} (ok : RowRespects f g P Q)
    (one : ∀ m n, rel U i m n → val f m n) (two : ∀ m n, rel T i m n → val g m n) :
    CrossRespects i U T P Q :=
  fun _ _ _ _ mn rs => ok _ _ _ _ (one _ _ mn) (two _ _ rs)

theorem movingBanks (H : ZF V) (trees : AddressTrees w a L W) (ad : AD w)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j)
    (left : PairSide w a L W k i j c₀ p₀ q₀ e₀ priv₀ local₀)
    (right : PairSide w a L W k i j c₁ p₁ q₁ e₁ priv₁ local₁)
    (left' : PairSide w a L W k i j c₀' p₀' q₀' e₀' priv₀ local₀)
    (right' : PairSide w a L W k i j c₁' p₁' q₁' e₁' priv₁ local₁)
    (dw : d ∈ w) (bw : b ∈ w) :
    ∃ U₀ U₁, CrossBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁
      c₀' c₁' p₀' p₁' q₀' q₁' e₀' e₁' U₀ U₁ ∧
      WindowDisplacement w I z o N d k i j b U₀ ∧ WindowDisplacement w I z o N d k i j b U₁ := by
  obtain ⟨U,act,far⟩ := displacedAction H num bank trees dw
  obtain ⟨f₀,f₁,row₀,row₁,common,one,two,_⟩ :=
    act.crossShared H trees ad ka left.common right.common left'.common right'.common bw
  have middle : ∃ σ τ, i ∈ a → CrossRow w a L W U i b σ ∧ CrossRow w a L W U i b τ ∧
      RowRespects σ σ (InGroup p₀) (InGroup p₀') ∧ RowRespects τ τ (InGroup p₁) (InGroup p₁') ∧
      RowRespects σ τ (MemberPair p₀ p₁ q₀ q₁) (MemberPair p₀' p₁' q₀' q₁') ∧
      RowRespects σ σ (MemberPair p₀ p₀ q₀ q₀) (MemberPair p₀' p₀' q₀' q₀') ∧
      RowRespects τ τ (MemberPair p₁ p₁ q₁ q₁) (MemberPair p₁' p₁' q₁' q₁') := by
    by_cases ia : i ∈ a
    · obtain ⟨σ,τ,s,t,a₀,a₁,m,m₀,m₁,_⟩ := act.crossMembers H trees ad ia left right left' right' bw
      exact ⟨σ,τ,fun _ => ⟨s,t,a₀,a₁,m,m₀,m₁⟩⟩
    exact ⟨w,w,fun h => (ia h).elim⟩
  obtain ⟨g₀,g₁,mid⟩ := middle
  have hi {many : Prop} {E E' : V} (old : ClassLabels w a L W j E many)
      (new' : ClassLabels w a L W j E' many) :
      ∃ σ, j ∈ a → CrossRow w a L W U j b σ ∧ RowRespects σ σ (InGroup E) (InGroup E') := by
    by_cases ja : j ∈ a
    · obtain ⟨σ,pσ,read,_⟩ := act.crossExtra H trees ad ja old new' bw
      exact ⟨σ,fun _ => ⟨pσ,read⟩⟩
    exact ⟨w,fun h => (ja h).elim⟩
  obtain ⟨h₀,hi₀⟩ := hi left.extra left'.extra
  obtain ⟨h₁,hi₁⟩ := hi right.extra right'.extra
  obtain ⟨U₀,act₀,far₀,low₀,vf₀,vg₀,vh₀⟩ := act.windowBank H trees zz tr num bank ki ij ka dw far
    row₀ (g := g₀) (h := h₀) (fun ia => (mid ia).1) (fun ja => (hi₀ ja).1)
  obtain ⟨U₁,act₁,far₁,low₁,vf₁,vg₁,vh₁⟩ := act.windowBank H trees zz tr num bank ki ij ka dw far
    row₁ (g := g₁) (h := h₁) (fun ia => (mid ia).2.1) (fun ja => (hi₁ ja).1)
  refine ⟨U₀,U₁,⟨act₀,act₁,fun r rk m n => (low₀ _ rk m n).trans (low₁ _ rk m n).symm,
    common.row vf₀ vf₁,one.row vf₀ vf₀,two.row vf₁ vf₁,?_,?_,?_,?_,?_,?_,?_⟩,far₀,far₁⟩
  · exact fun m n r s mn => ((mid (act₀.types mn).1).2.2.1.row vg₀ vg₀) m n r s mn
  · exact fun m n r s mn => ((mid (act₁.types mn).1).2.2.2.1.row vg₁ vg₁) m n r s mn
  · exact fun m n r s mn => ((mid (act₀.types mn).1).2.2.2.2.1.row vg₀ vg₁) m n r s mn
  · exact fun m n r s mn => ((mid (act₀.types mn).1).2.2.2.2.2.1.row vg₀ vg₀) m n r s mn
  · exact fun m n r s mn => ((mid (act₁.types mn).1).2.2.2.2.2.2.row vg₁ vg₁) m n r s mn
  · exact fun m n r s mn => ((hi₀ (act₀.types mn).1).2.row vh₀ vh₀) m n r s mn
  exact fun m n r s mn => ((hi₁ (act₁.types mn).1).2.row vh₁ vh₁) m n r s mn

#print axioms movingBanks
end IU4102.Native
