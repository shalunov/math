import IU4102VectorBase
import IU4102ResidualLower
import IU4102MobileTriple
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

variable {P' : V}

/-- Both tests pass on representatives agreeing with the same physical
triple at every row through the split, including the split itself. -/
def OnPrefix (w i V₀ V₁ V₂ V₃ U₀ U₁ D₀ D₁ D₂ : V) : Prop :=
  ∃ r s Y₀ Y₁ Y₂ Y₃,
    maps r w w ∧ maps s w w ∧ Passes w U₀ r ∧ Passes w U₁ s ∧
    val V₀ r Y₀ ∧ val V₁ r Y₂ ∧ val V₂ s Y₁ ∧ val V₃ s Y₃ ∧
    RawBelow D₀ Y₀ i ∧ RawBelow D₁ Y₁ i ∧ RawBelow D₂ Y₂ i ∧ RawBelow D₂ Y₃ i

theorem extendAtSplit (H : ZF V) (ka : k ∈ a) (ki : succ k i)
    (low : RawBelow Z D k) (low' : RawBelow Z Y k) (tail' : RawAfter a T D k)
    (split : SameSplit k T Y) : RawBelow D Y i := by
  intro j ji f
  rcases (ki _).mp ji with jk|rfl
  · exact (low _ jk f).symm.trans (low' _ jk f)
  exact (tail' _ ka (noSelfMem H _) f).symm.trans (split f)

theorem DenseOverSplit.shift (H : ZF V) (ka : k ∈ a)
    (l : RawAfter a D₀ Y₀ k) (r' : RawAfter a D₂ Y₂ k)
    (dense : DenseOverSplit w k V₀ V₁ U₀ D₀ D₂) : DenseOverSplit w k V₀ V₁ U₀ Y₀ Y₂ := by
  intro r Y Z d ry rz sy sz dw
  have left := l k ka (noSelfMem H _)
  have right' := r' k ka (noSelfMem H _)
  obtain ⟨s,Y',Z',gs,eq,ps,hy,hz,ly,lz⟩ := dense _ _ _ _ ry rz
    (fun f => (left f).trans (sy f)) (fun f => (right' f).trans (sz f)) dw
  exact ⟨s,Y',Z',gs,eq,ps,hy,hz,fun f => (left f).symm.trans (ly f),
    fun f => (right' f).symm.trans (lz f)⟩

def PrefixVectorBase (w a L W I z o N X B E k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ V₀ V₁ V₂ V₃ D F₀ t J U : V) : Prop :=
  ∀ U₀ U₁, RealTests w U₀ → RealTests w U₁ →
    ∃ D₀ D₁ D₂, TripleCore w a L W X B E I z o N k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ ∧ MeetsByIndex w a L W p₄ p₅ D D₀ D₁ ∧
      VectorOnTriple w a L W X F₀ t J k U D₀ D₁ D₂ ∧
      DenseOverSplit w k V₀ V₁ U₀ D₀ D₂ ∧ DenseOverSplit w k V₂ V₃ U₁ D₁ D₂ ∧
      PartTrials w a L W k i D₂ (Incident c₂) ∧ OnPrefix w i V₀ V₁ V₂ V₃ U₀ U₁ D₀ D₁ D₂ ∧
      BothMatrices w a L W I z o N k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ V₀ V₁ V₂ V₃ D₀ D₁ D₂ ∧
      ∀ T₀ T₁, MatrixTests w k i j c₀ V₁ T₀ → MatrixTests w k i j c₁ V₃ T₁ →
        ReachesThree w a L W V₀ V₁ V₂ V₃ p₄ p₅ T₀ T₁ D D₀ D₁ D₂

#print axioms extendAtSplit
#print axioms DenseOverSplit.shift
end IU4102.Native
