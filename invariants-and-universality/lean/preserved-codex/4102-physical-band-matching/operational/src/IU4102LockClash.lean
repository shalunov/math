import IU4102LockBlock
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



def SectionClash (w a L W I z o N k u v M r p₄ p₅ D₀ D₁ T₀ D' s : V) : Prop :=
  ∀ b, b ∈ w → ∃ S₀ S₁ U₀ U₁ l t d,
    PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₀ U₁ D₀ D₁ s b ∧
    MarkBank w a L W S₀ ∧ MarkBank w a L W S₁ ∧
    l ∈ w ∧ maps t w w ∧ Locks u v M r t ∧ SameWord s t b ∧ sub b d ∧
    Passes w D' t ∧ Served w T₀ l t d ∧
    ∀ q U' Y, maps q w w → Locks u v M r q → KeepsAssignments S₀ U₀ U' →
      DiagramMove w a L W U' D₀ Y → val p₄ q Y → ¬ row T₀ l q ∧ ¬ SameWord t q d

theorem BlockedTrace.clash (H : ZF V) (hw : omega w)
    (blocked : BlockedTrace w a L W I z o N k i u v M r p₄ p₅ D₀ D₁ T₀ s)
    (gs : maps s w w) (safe : SafeSection w u v M D' r)
    (tests : RealTests w T₀) (strong : ∀ q, Passes w D' q → Passes w T₀ q) :
    SectionClash w a L W I z o N k u v M r p₄ p₅ D₀ D₁ T₀ D' s := by
  intro b bw
  obtain ⟨S₀,S₁,U₀,U₁,_,_,_,_,l,win,b₀,b₁,_,_,_,_,_,lw,_,bad⟩ := blocked.2 b bw
  obtain ⟨t,_,gt,lock,same,_,pass,_⟩ := safe s b l gs blocked.1 bw lw
  obtain ⟨d,bd,serve⟩ := tests.serve H hw (strong t pass) bw lw
  refine ⟨S₀,S₁,U₀,U₁,l,t,d,win,b₀,b₁,lw,gt,lock,same,bd,pass,serve,?_⟩
  intro q U' Y gq match' keep mv qy
  have no : ¬ row T₀ l q := bad q U' Y match' keep mv qy
  exact ⟨no,fun st => no (serve.2 q gq st)⟩


end IU4102.Native
