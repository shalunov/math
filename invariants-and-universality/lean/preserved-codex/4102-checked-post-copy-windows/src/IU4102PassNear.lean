import IU4102IncidentReadback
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



theorem IndependentChart.nearPair (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (rd : val p₄ r D) (rt : val p₅ r T) (sy : val p₄ s Y) (sz : val p₅ s Z)
    (bw : b ∈ w) (rs : SameWord r s b) :
    Near w I z o N b D Y ∧ Near w I z o N b T Z := by
  obtain ⟨x,rx,xd⟩ := (pair'.fst r D).mp rd
  obtain ⟨y,ry,yt⟩ := (pair'.snd r T).mp rt
  obtain ⟨x',sx,xy⟩ := (pair'.fst s Y).mp sy
  obtain ⟨y',sy',yz⟩ := (pair'.snd s Z).mp sz
  have prod := pair'.splice.product
  obtain ⟨l,rl⟩ := total prod.snd (typed prod.fst rx).1
  obtain ⟨l',sl⟩ := total prod.snd (typed prod.fst sx).1
  have head₀ := (pair'.splice.atPair rx rl).mp ry
  have head₁ := (pair'.splice.atPair sx sl).mp sy'
  obtain ⟨xx,ll⟩ := (prod.prefixEq _ _ _ _ _ _ _ rx rl sx sl bw).mp rs
  refine ⟨(chart.openCylinder H hw num bank xd (typed chart.fn xy).2 b).mpr ⟨x',xy,xx⟩,
    (chart.openCylinder H hw num bank yt (typed chart.fn yz).2 b).mpr ⟨y',yz,?_⟩⟩
  intro j t jb
  by_cases js : j ∈ S'
  · exact (head₀.head _ _ js).symm.trans ((xx j t jb).trans (head₁.head _ _ js))
  exact (head₀.tail js t).trans ((ll j t jb).trans (head₁.tail js t).symm)

theorem IncidentLevel.types (ki : succ k i) (ij : succ i j) (jl : succ j l)
    (ka : k ∈ a) (ia : i ∈ a) (ax : IncidentLevel a k i j l x y) :
    x ∈ a ∧ succ x y ∧ (x ≠ k → ∃ r, succ r x) := by
  rcases ax with ⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey,ja⟩
  · subst x y
    exact ⟨ka,ki,fun bad => (bad rfl).elim⟩
  · subst x y
    exact ⟨ia,ij,fun _ => ⟨k,ki⟩⟩
  subst x y
  exact ⟨ja,jl,fun _ => ⟨i,ij⟩⟩

end IU4102.Native
