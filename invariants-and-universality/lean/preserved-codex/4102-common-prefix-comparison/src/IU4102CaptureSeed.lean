import IU4102TripleStream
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

theorem SplitChart.capture (H : ZF V) (ka : k ∈ a)
    (space : ∀ D, D ∈ X ↔ RawAddressData w a D)
    (ch : SplitChart w I z o a D k h X p) (gx : maps x w w)
    (give : ∀ b v, b ∈ w → SlotDatum D k h b v → TrialCell w I z o x k b v) :
    val p x D := by
  obtain ⟨T,xt⟩ := total ch.chart gx
  have raw := (space T).mp (typed ch.chart xt).2
  obtain ⟨S,ds⟩ := total ch.base.family ka
  obtain ⟨U,tu⟩ := total raw.family ka
  have eq : S = U := by
    apply graphValUnique H (ch.base.roster ds) (raw.roster tu)
    have fwd (m v : V) (mv : val S m v) : val U m v := by
      obtain ⟨b,mb⟩ := total ch.slots (typed (ch.base.roster ds) mv).1
      exact (raw.readCell tu).mp ((ch.atSlot ka xt mb).mpr
        (give b v (typed ch.slots mb).2 ⟨m,mb,S,ds,mv⟩))
    intro m v
    refine ⟨fwd m v,?_⟩
    intro mv
    obtain ⟨u,mu⟩ := total (ch.base.roster ds) (typed (raw.roster tu) mv).1
    exact (unique (raw.roster tu) (fwd m u mu) mv) ▸ mu
  have same : D = T := by
    apply graphValUnique H ch.base.family raw.family
    intro i r
    by_cases ik : i = k
    · subst i
      subst U
      exact ⟨fun dr => (unique ch.base.family ds dr) ▸ tu,
        fun tr => (unique raw.family tu tr) ▸ ds⟩
    exact ch.away xt ik r
  exact same.symm ▸ xt

theorem ThreeCharts.capture (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (num : PairNumbering w I z o) (ka : k ∈ a)
    (seed : TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂)
    (ch : ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f g₀ g₁ h₀ h₁ u₀ u₁ u₂) :
    ∃ x, maps x w w ∧ val u₀ x D₀ ∧ val u₁ x D₁ ∧ val u₂ x D₂ := by
  obtain ⟨x,gx,give⟩ := ch.stream H hw num seed
  exact ⟨x,gx,ch.left.capture H ka data.raw gx (fun b v bw d' => give b v bw (.inl d')),
    ch.right.capture H ka data.raw gx (fun b v bw d' => give b v bw (.inr (.inl d'))),
    ch.mid.capture H ka data.raw gx (fun b v bw d' => give b v bw (.inr (.inr d')))⟩


end IU4102.Native
