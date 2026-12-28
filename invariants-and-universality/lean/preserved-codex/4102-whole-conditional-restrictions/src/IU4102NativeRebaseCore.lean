import IU4102JointRebaseCore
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

theorem TripleCore.rebaseAtSplit (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃) (labels : TripleLabels w c₀ c₁ c₃ c₄ f₂ g₀ g₁ h₀ h₁)
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (lad : ladder w a L) (tw : tower w a L C E Q) (tri : TripleCore w a L W X B E I z o N k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂)
    (gx : maps x w w)
    (hd : LabelRead w I z o k h₀ D₀ x) (ht : LabelRead w I z o k h₁ D₁ x) :
    ∃ Y₂, TripleCore w a L W X B E I z o N k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ Y₂ ∧
      LabelRead w I z o k f₂ Y₂ x ∧ (∀ r, r ≠ k → ∀ g, val D₂ r g ↔ val Y₂ r g) := by
  have ka := trees.height.1 _ ia _ (succMem ki)
  have seed := tri.seed
  obtain ⟨_,ch₀⟩ := splitChart H trees.nats num chart.space seed.in₀ k labels.left.labels
  obtain ⟨_,ch₁⟩ := splitChart H trees.nats num chart.space seed.in₁ k labels.right.labels
  obtain ⟨_,ch₂⟩ := splitChart H trees.nats num chart.space seed.in₂ k labels.colours.first
  have x₀ := ch₀.capture H ka chart.space gx (fun _ _ _ ⟨m,mb,mv⟩ => hd m _ _ mb mv)
  have x₁ := ch₁.capture H ka chart.space gx (fun _ _ _ ⟨m,mb,mv⟩ => ht m _ _ mb mv)
  obtain ⟨Y₂,x₂⟩ := total ch₂.chart gx
  have l := ch₀.typedPair H ka ki ij ch₂ pat.mid₀.common labels.left seed.left x₀ x₂
  have r' := ch₁.typedPair H ka ki ij ch₂ pat.mid₁.common labels.right seed.right x₁ x₂
  have ex := tri.bothSides.install H trees.height ia ki ij ch₂ x₂
  have yx := (typed ch₂.chart x₂).2
  have mid := (chart.space _).mp yx
  obtain ⟨J,yj⟩ := total data.family yx
  obtain ⟨J',dj,sp⟩ := seed.initial
  have same : RawBelow D₂ Y₂ k := fun b bk => ch₂.away x₂ (fun eq => (noSelfMem H k) (eq ▸ bk))
  have dgm : ReadDiagrams w a L W P A G K M C E Q X B D₂ Y₂ J' J :=
    ⟨data.toFixedBank,trees.nats,trees.height,lad,tw,dj,yj⟩
  have initial : SimplePrefix E J k := fun b bk v bv =>
    sp b bk v ((dgm.commonRead H ka same b bk v).mpr bv)
  exact ⟨Y₂,⟨⟨seed.in₀,seed.in₁,yx,l,r',J,yj,initial⟩,ex,
    typedWindows H trees num bank chart mask pair' ka l.1 ki ij ia pat.out₀ pat.mid₀
      ((chart.space _).mp seed.in₀) mid l ex.1,
    typedWindows H trees num bank chart mask pair' ka r'.1 ki ij ia pat.out₁ pat.mid₁
      ((chart.space _).mp seed.in₁) mid r' ex.2⟩,ch₂.produces ka x₂,fun _ => ch₂.away x₂⟩

#print axioms TripleCore.rebaseAtSplit
end IU4102.Native
