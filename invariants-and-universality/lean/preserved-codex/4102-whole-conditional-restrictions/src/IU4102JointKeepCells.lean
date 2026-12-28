import IU4102JointActionRead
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

def KeepsCells (k b Y Z : V) : Prop :=
  ∀ n v, n ∈ b → rel Y k n v → rel Z k n v

theorem SplitChart.fixedBlock (H : ZF V) (hw : omega w) (ka : k ∈ a)
    (chart : PhysicalChart w a I z o N X p)
    (splt : SplitChart w I z o a Y k h X A)
    (ty : val A y T) (bw : b ∈ w)
    (forced : ∀ n t v, n ∈ b → val h n t → rel Y k n v → TrialCell w I z o y k t v)
    (useAll : ∀ j i m n, j ∈ d → CellPosition w I z o N j i m n → m ∈ b ∧ n ∈ b) :
    KeepsCells k b Y T ∧ Near w I z o N d Y T := by
  have keep : KeepsCells k b Y T := by
    intro n v nb nv
    obtain ⟨t,nt⟩ := total splt.slots ((omegaOrd H hw).1 _ bw _ nb)
    exact (splt.atSlot ka ty nt).mpr (forced _ _ _ nb nt nv)
  refine ⟨keep,?_⟩
  have raw := (chart.space _).mp (typed splt.chart ty).2
  intro j i m n r s jd pos mr ms
  have same : rel T i m r := by
    by_cases eq : i = k
    · subst i
      exact keep _ _ (useAll _ _ _ _ jd pos).1 mr
    obtain ⟨u,iu,mu⟩ := mr
    exact ⟨u,(splt.away ty eq _).mp iu,mu⟩
  cases raw.cellUnique same ms
  exact ⟨Iff.rfl,fun _ _ => Iff.rfl⟩

theorem KeepsCells.weaken (keep : KeepsCells k b Y T) (sub' : sub d b)
    (eq : SameSplit k T Z) : KeepsCells k d Y Z := by
  intro m x md mx
  obtain ⟨s,ks,sx⟩ := keep _ _ (sub' _ md) mx
  exact ⟨s,(eq _).mp ks,sx⟩

def ActionSections (w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ T D₀ D₂ : V) : Prop :=
  ∀ U₀ U Y₀ Y s d b, JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U →
    DiagramMove w a L W U₀ D₀ Y₀ → DiagramMove w a L W U D₂ Y →
    val V₀ s Y₀ → val V₁ s Y → d ∈ w → b ∈ w →
    ∃ r Z₀ Z, maps r w w ∧ SameWord s r d ∧ Passes w T r ∧ val V₀ r Z₀ ∧ val V₁ r Z ∧
      KeepsCells k b Y₀ Z₀ ∧ KeepsCells k b Y Z


end IU4102.Native
