import IU4102OuterSeed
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

theorem DualPattern.independentOuter
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      False False False False local₂ local₃)
    (in₀ : D₀ ∈ X) (in₁ : D₁ ∈ X) (in₂ : D₂ ∈ X)
    (pre₀ : RawBelow D₀ D₂ k) (pre₁ : RawBelow D₁ D₂ k)
    (initial : ∃ J, val B D₂ J ∧ SimplePrefix E J k) :
    OuterSeed X B E k i j c₃ c₄ p₂ p₃ q₂ q₃ e₂ e₃ D₀ D₁ D₂ := by
  have same {p m n : V} (gp : inj p) (g : InGroup p m n) : m = n := by
    obtain ⟨d,md,nd⟩ := g
    exact gp m n d md nd
  refine ⟨in₀,in₁,in₂,pre₀,pre₁,?_,?_,?_,?_,initial⟩
  · intro m n b g _
    rw [same (pat.out₀.classes.unique id) g]
  · intro m n b g _
    rw [same (pat.out₁.classes.unique id) g]
  · intro m n b g _
    rw [same (pat.out₀.extra.unique And.right) g]
  · intro m n b g _
    rw [same (pat.out₁.extra.unique And.right) g]

def StableBit (w F₀ t u₀ u₁ u₂ x k i : V) : Prop :=
  HoldsOn w x k (fun y =>
    (ChartBit F₀ t u₀ u₂ y i ↔ ForcedBit w F₀ t u₀ u₂ x k i) ∧
    (ChartBit F₀ t u₁ u₂ y i ↔ ForcedBit w F₀ t u₁ u₂ x k i) ∧
    (ChartBit F₀ t u₀ u₁ y i ↔ ForcedBit w F₀ t u₀ u₁ x k i))

theorem stableRefinement (H : ZF V) (hw : omega w) (ad : AD w)
    (gx : maps x w w) (kw : k ∈ w) (F₀ t u₀ u₁ u₂ i : V) :
    ∃ y l, maps y w w ∧ l ∈ w ∧ SameWord x y k ∧ sub k l ∧
      StableBit w F₀ t u₀ u₁ u₂ y l i := by
  obtain ⟨a,b,ga,bw,xa,kb,one⟩ := bitDecision H hw ad gx kw F₀ t u₀ u₂ i
  obtain ⟨c,d,gc,dw,ac,bd,two'⟩ := bitDecision H hw ad ga bw F₀ t u₁ u₂ i
  obtain ⟨y,l,gy,lw,cy,dl,three⟩ := bitDecision H hw ad gc dw F₀ t u₀ u₁ i
  have ay := ac.trans (cy.cut bd)
  have bl : sub b l := fun j jb => dl j (bd j jb)
  exact ⟨y,l,gy,lw,xa.trans (ay.cut kb),fun j jk => bl j (kb j jk),
    ((one.narrow ay bl).constant H hw ad gy lw).combine H hw
      (((two'.narrow cy dl).constant H hw ad gy lw).combine H hw
        (three.constant H hw ad gy lw))⟩

def DeniesBit (w F₀ t p q x k i : V) : Prop :=
  HoldsOn w x k (fun y => ¬ ChartBit F₀ t p q y i)

theorem StableBit.fails (stable : StableBit w F₀ t u₀ u₁ u₂ x k i)
    (test : Triangle (ForcedBit w F₀ t u₀ u₂ x k i) (ForcedBit w F₀ t u₁ u₂ x k i)
      (ForcedBit w F₀ t u₀ u₁ x k i)) :
    ForcedBit w F₀ t u₀ u₁ x k i ∨
      DeniesBit w F₀ t u₀ u₁ x k i ∧
      (DeniesBit w F₀ t u₀ u₂ x k i ∨ DeniesBit w F₀ t u₁ u₂ x k i) := by
  by_cases yes : ForcedBit w F₀ t u₀ u₁ x k i
  · exact .inl yes
  obtain ⟨D,gD,read⟩ := stable
  refine .inr ⟨⟨D,gD,fun y gy p ok bit => yes ((read y gy p ok).2.2.mp bit)⟩,?_⟩
  by_cases pos : ForcedBit w F₀ t u₀ u₂ x k i
  · exact .inr ⟨D,gD,fun y gy p ok bit => yes (test.1 pos ((read y gy p ok).2.1.mp bit))⟩
  exact .inl ⟨D,gD,fun y gy p ok bit => pos ((read y gy p ok).1.mp bit)⟩


end IU4102.Native
