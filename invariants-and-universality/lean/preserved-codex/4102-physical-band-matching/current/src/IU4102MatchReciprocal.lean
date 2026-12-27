import IU4102MatchEscape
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


def AdjacentVariation (w a L W I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ p₄ p₅ D₀ D₂ r : V) : Prop :=
  ∀ S₀ S₁ U₀ U₁ Y₀ Y₂ s d,
    JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U₁ →
    PairWindow w a L W I z o N k p₄ p₅ D₀ D₂ S₀ S₁ U₀ U₁ Y₀ Y₂ s d →
    MarkBank w a L W S₁ →
    ∃ T U₂ Y₃ s', MarkBank w a L W T ∧ IncludesMarks S₁ T ∧
      Revision w a L W i S₁ U₁ U₂ ∧ JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U₂ ∧
      TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ Y₀ Y₃ ∧ SameWord s s' d ∧
      PairWindow w a L W I z o N k p₄ p₅ D₀ D₂ S₀ T U₀ U₂ Y₀ Y₃ s' d ∧
      EscapesSplit w a I z o N X k i r D₂ Y₃

def ReciprocalVariations (w a L W I z o N X k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ : V) : Prop :=
  ∀ m, m ∈ w → ∃ r₀ r₁, val c₁ m r₀ ∧ val c₀ m r₁ ∧
    AdjacentVariation w a L W I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ p₄ p₅ D₀ D₂ r₀ ∧
    AdjacentVariation w a L W I z o N X k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ p₄ p₅ D₁ D₂ r₁

theorem TripleWindows.reciprocal (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (tri : TripleWindows w a L W X B E I z o N k i j l c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂) :
    ReciprocalVariations w a L W I z o N X k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ := by
  intro m mw
  obtain ⟨r₀,mr₀⟩ := total pat.parts.right.labels mw
  obtain ⟨r₁,mr₁⟩ := total pat.parts.left.labels mw
  refine ⟨r₀,r₁,mr₀,mr₁,?_,?_⟩
  · intro _ _ _ _ _ _ _ _ joint win marks
    exact tri.bothSides.1.outside H trees num bank chart mask pair' ki ij ia
      pat.out₀ pat.mid₀ tri.seed.left joint win marks (typed pat.parts.right.labels mr₀).2
      (fun ⟨_,h⟩ => pat.parts.between _ _ _ h mr₀)
  intro _ _ _ _ _ _ _ _ joint win marks
  exact tri.bothSides.2.outside H trees num bank chart mask pair' ki ij ia
    pat.out₁ pat.mid₁ tri.seed.right joint win marks (typed pat.parts.left.labels mr₁).2
    (fun ⟨_,h⟩ => pat.parts.between _ _ _ mr₁ h)

def OffSection (w a L W I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ p₄ p₅ D₀ D₂ r d : V) : Prop :=
  ∃ S₀ S₁ U₀ U₁ Y Z s, JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U₁ ∧ TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ Y Z ∧
    PairWindow w a L W I z o N k p₄ p₅ D₀ D₂ S₀ S₁ U₀ U₁ Y Z s d ∧
    EscapesSplit w a I z o N X k i r D₂ Z

theorem AdjacentVariation.witness
    (step : AdjacentVariation w a L W I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ p₄ p₅ D₀ D₂ r)
    (init : TypedWindows w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ p₁ p₃ q₃ q₁ p₄ p₅ D₀ D₂)
    (dw : d ∈ w) :
    OffSection w a L W I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ p₄ p₅ D₀ D₂ r d := by
  obtain ⟨_,_,_,_,_,_,_,marks,win,_,joint,_⟩ := init.1 d dw
  obtain ⟨_,_,_,_,_,_,_,act,typed',_,out,no⟩ := step _ _ _ _ _ _ _ _ joint win marks
  exact ⟨_,_,_,_,_,_,_,act,typed',out,no⟩


end IU4102.Native
