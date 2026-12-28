import IU4102JointMoveTests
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

theorem RawAddressData.restoreRow (H : ZF V) (ka : k ∈ a)
    (base : RawAddressData w a T) (incoming : RawAddressData w a Z) :
    ∃ Q, RawAddressData w a Q ∧ SameSplit k Z Q ∧
      ∀ r m n, r ≠ k → (LinkBit T r m n ↔ LinkBit Q r m n) := by
  obtain ⟨F',kf⟩ := total incoming.family ka
  obtain ⟨Q,eq⟩ := changeAtExists H base.family k F'
  have set' := (eq Q).mpr rfl
  have fit : EntryFits w k F' := ⟨incoming.base _ _ kf,fun ⟨j,jk⟩ =>
    incoming.successor _ _ _ kf jk,incoming.limit _ _ kf⟩
  refine ⟨Q,changeAtTyped base fit set',?_,?_⟩
  · intro v
    constructor
    · intro kv
      exact (set'.2 _ _).mpr ⟨ka,.inl ⟨rfl,unique incoming.family kv kf⟩⟩
    intro kv
    rcases ((set'.2 _ _).mp kv).2 with ⟨_,rfl⟩|⟨bad,_⟩
    · exact kf
    exact (bad rfl).elim
  intro r m n ne
  have same : ∀ t, val T r t ↔ val Q r t := by
    intro t
    rw [set'.2]
    exact ⟨fun rt => ⟨(typed base.family rt).1,.inr ⟨ne,rt⟩⟩,
      fun h' => (h'.2.resolve_left (fun h => ne h.1)).2⟩
  exact ⟨fun ⟨t,mt,nt⟩ => ⟨t,(relReplace same _ _).mp mt,nt⟩,
    fun ⟨t,mt,nt⟩ => ⟨t,(relReplace same _ _).mpr mt,nt⟩⟩

def FullWindow (k i j c b h Y Z : V) : Prop :=
  PrivateSlots k c b Y Z ∧
  (∀ t r, t ∈ b → r ∈ b → ¬ Incident c r → (LinkBit Y i t r ↔ LinkBit Z i t r)) ∧
  (∀ t r, t ∈ b → r ∈ h → (LinkBit Y j r t ↔ LinkBit Z j r t))


end IU4102.Native
