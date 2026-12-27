import IU4102FiniteSeparation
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

def TripleAvoid (w B E k c₀ c₁ c₃ c₄ u₀ u₁ u₂ : V) : Prop :=
  ∀ m n, m ∈ w → n ∈ w →
    (¬ SharedIndex c₃ c₀ m n → AvoidNode w B E k u₀ u₂ m n) ∧
    (¬ SharedIndex c₄ c₁ m n → AvoidNode w B E k u₁ u₂ m n) ∧
    AvoidNode w B E k u₀ u₁ m n

theorem ThreeCharts.avoid (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q) (num : PairNumbering w I z o) (ka : k ∈ a)
    (seed : TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂)
    (ch : ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f g₀ g₁ h₀ h₁ u₀ u₁ u₂) :
    TripleAvoid w B E k c₀ c₁ c₃ c₄ u₀ u₁ u₂ := by
  obtain ⟨J₂,mj,s⟩ := seed.initial
  have old (D : V) (dx : D ∈ X) (pre : RawBelow D D₂ k) :
      ∃ J, val B D J ∧ SimplePrefix E J k := by
    obtain ⟨J,dj⟩ := total data.family dx
    have dgm : ReadDiagrams w a L W P A G K M C E Q X B D D₂ J J₂ :=
      ⟨data.toFixedBank,hw,ha,lad,tw,dj,mj⟩
    exact ⟨J,dj,fun b bk v jv => s b bk v ((dgm.commonRead H ka pre b bk v).mp jv)⟩
  obtain ⟨J₀,b₀,s₀⟩ := old D₀ seed.in₀ seed.left.1
  obtain ⟨J₁,b₁,s₁⟩ := old D₁ seed.in₁ seed.right.1
  intro m n mw nw
  obtain ⟨b,mb⟩ := total ch.left.slots mw
  obtain ⟨d,md⟩ := total ch.right.slots mw
  obtain ⟨r,nr⟩ := total ch.right.slots nw
  obtain ⟨l,nl⟩ := total ch.mid.slots nw
  have col := ch.labels.colours
  exact ⟨fun miss => data.avoidNode H hw ha lad tw num ka ch.left ch.mid b₀ s₀ seed.left.1 mb nl
      (fun eq => miss ((ch.labels.left.exact col.i₀ col.sep₀₁ mb nl).mp eq)),
    fun miss => data.avoidNode H hw ha lad tw num ka ch.right ch.mid b₁ s₁ seed.right.1 md nl
      (fun eq => miss ((ch.labels.right.exact col.i₀ col.sep₀₂ md nl).mp eq)),
    data.avoidNode H hw ha lad tw num ka ch.left ch.right b₀ s₀
      (seed.left.1.trans seed.right.1.symm) mb nr
      (fun eq => ch.labels.disjoint m n b mb (eq.symm ▸ nr))⟩


end IU4102.Native
