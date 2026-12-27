import IU4102DualPattern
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

structure TripleSeed (X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂ : V) : Prop where
  in₀ : D₀ ∈ X
  in₁ : D₁ ∈ X
  in₂ : D₂ ∈ X
  left : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D₀ D₂
  right : TypedPair k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ D₁ D₂
  initial : ∃ J, val B D₂ J ∧ SimplePrefix E J k

structure ThreeCharts (w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f g₀ g₁ h₀ h₁ u₀ u₁ u₂ : V) : Prop where
  labels : TripleLabels w c₀ c₁ c₃ c₄ f g₀ g₁ h₀ h₁
  left : SplitChart w I z o a D₀ k h₀ X u₀
  right : SplitChart w I z o a D₁ k h₁ X u₁
  mid : SplitChart w I z o a D₂ k f X u₂

structure JointSplit (X R B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
    x₀ x₁ x₂ : V) (priv₀ priv₁ : Prop) : Prop where
  left : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ x₀ x₂
  right : TypedPair k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ x₁ x₂
  first : Compared X R B E k c₃ c₀ x₀ x₂ priv₀
  second : Compared X R B E k c₄ c₁ x₁ x₂ priv₁
  outer : Separate X R B E k x₀ x₁

theorem DualPattern.charts (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (num : PairNumbering w I z o) (ad : AD w)
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (seed : TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂) :
    ∃ f g₀ g₁ h₀ h₁ u₀ u₁ u₂, ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f g₀ g₁ h₀ h₁ u₀ u₁ u₂ := by
  obtain ⟨f,g₀,g₁,h₀,h₁,label⟩ := pat.tripleLabels H hw ad
  obtain ⟨u₀,l⟩ := splitChart H hw num data.raw seed.in₀ k label.left.labels
  obtain ⟨u₁,r'⟩ := splitChart H hw num data.raw seed.in₁ k label.right.labels
  obtain ⟨u₂,m⟩ := splitChart H hw num data.raw seed.in₂ k label.colours.first
  exact ⟨f,g₀,g₁,h₀,h₁,u₀,u₁,u₂,label,l,r',m⟩

theorem ThreeCharts.compare (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q) (num : PairNumbering w I z o) (ka : k ∈ a)
    (ki : succ k i) (ij : succ i j) (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (seed : TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂)
    (ch : ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f g₀ g₁ h₀ h₁ u₀ u₁ u₂)
    (l : val u₀ t x₀) (r' : val u₁ t x₁) (m : val u₂ t x₂)
    (free : FreeColumns w I z o t) :
    JointSplit X R B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      x₀ x₁ x₂ priv₀ priv₁ := by
  obtain ⟨J₂,mj,s⟩ := seed.initial
  have old (D : V) (dx : D ∈ X) (pre : RawBelow D D₂ k) :
      ∃ J, val B D J ∧ SimplePrefix E J k := by
    obtain ⟨J,dj⟩ := total data.family dx
    have dgm : ReadDiagrams w a L W P A G K M C E Q X B D D₂ J J₂ :=
      ⟨data.toFixedBank,hw,ha,lad,tw,dj,mj⟩
    exact ⟨J,dj,fun b bk v jv => s b bk v ((dgm.commonRead H ka pre b bk v).mp jv)⟩
  obtain ⟨J₀,b₀,s₀⟩ := old D₀ seed.in₀ seed.left.1
  obtain ⟨J₁,b₁,s₁⟩ := old D₁ seed.in₁ seed.right.1
  have lp := ch.left.typedPair H ka ki ij ch.mid pat.parts.left ch.labels.left seed.left l m
  have rp := ch.right.typedPair H ka ki ij ch.mid pat.parts.right ch.labels.right seed.right r' m
  have col := ch.labels.colours
  exact ⟨lp,rp,data.compareWing H hw ha lad tw num ka pat.out₀ pat.mid₀
    ch.left ch.mid ch.labels.left col.i₀ col.sep₀₁ b₀ s₀ l m free lp,
    data.compareWing H hw ha lad tw num ka pat.out₁ pat.mid₁
    ch.right ch.mid ch.labels.right col.i₀ col.sep₀₂ b₁ s₁ r' m free rp,
    data.outerFork H hw ha lad tw num ka ch.left ch.right ch.labels.disjoint b₀ s₀
      (seed.left.1.trans seed.right.1.symm) l r' free⟩


end IU4102.Native
