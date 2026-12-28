import IU4102TypedNegative
import IU4102FixedPassages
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

/-- At any prescribed first split, obtain a chart testing all strictly
later observers at once. There is no dependence on the pair to be tested. -/
theorem PhysicalFamily.typedNegative (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O) (tw : tower w a L C E Q)
    (ad : AD w) (oθ : ord θ) (ls : MapList X R a θ F₀)
    (phy : PhysicalFamily w a L W X O R B E θ F₀ t I z o e N h u v T S J U D)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂) :
    ∃ V₀ V₁, OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ ∧
      ResidualNegative w F₀ t J k V₀ V₁ := by
  obtain ⟨_,_,_,_,mask,pair',base⟩ := phy.disagreement.independentVector H trees.nats ad
    trees.height data trees.ladders tw phy.numbering phy.bank phy.chart oθ ls phy.classes phy.read ka
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pat⟩ :=
    trees.dualPattern H ad k i j priv₀ priv₀ local₀ local₀ local₂ local₂
  obtain ⟨_,seed⟩ := data.initialTriple H trees.nats trees.height trees.ladders tw ka ki ij pat
  obtain ⟨d,dw,_⟩ := trees.nats.1.1
  obtain ⟨_,_,cross,_⟩ := movingBanks H trees ad zz tr phy.numbering phy.bank ka ki ij
    pat.out₀ pat.mid₀ wing mid dw dw
  have r₀ := (phy.chart.space _).mp seed.in₀
  have r₂ := (phy.chart.space _).mp seed.in₂
  obtain ⟨_,ra,ea⟩ := cross.left.diagram H trees r₀
  obtain ⟨_,rb,eb⟩ := cross.right.diagram H trees r₂
  have src := cross.transport H trees ka ki ij wing mid
    ⟨cross.left,r₀,ra,(ea _).mpr rfl⟩ ⟨cross.right,r₂,rb,(eb _).mpr rfl⟩ seed.left
  obtain ⟨V₀,V₁,full⟩ := pair'.fullTyped H trees.nats trees.height phy.numbering phy.bank
    phy.chart mask ka ki ij wing mid ((phy.chart.space _).mpr ra) ((phy.chart.space _).mpr rb) src
  exact ⟨V₀,V₁,full,full.allNegative H trees zz tr data tw phy.numbering phy.bank phy.chart ka ki ij
    mask pair' ad oθ ls phy.classes phy.read base wing mid⟩

#print axioms PhysicalFamily.typedNegative
end IU4102.Native
