import IU4102TypedWindows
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



structure TripleWindows (w a L W X B E I z o N k i j l c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃
    e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ : V) : Prop where
  seed : TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂
  first : PostCopy w a L W k i j l p₂ e₂ D₀
  second : PostCopy w a L W k i j l p₃ e₃ D₁
  bothSides : BothExtensions w a L W i j c₀ c₁ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D₂
  beginOuter : StartsWith w a L W I z o N k p₄ p₅ D₀ D₁ (fun _ Y₀ Y₁ => RawBelow Y₀ Y₁ k)
  outer : OuterWindows w a L W I z o N k i j l p₂ p₃ e₂ e₃ p₄ p₅ D₀ D₁
  firstMiddle : TypedWindows w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ p₁ p₃ q₃ q₁ p₄ p₅ D₀ D₂
  secondMiddle : TypedWindows w a L W I z o N k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ p₀ p₂ q₂ q₀ p₄ p₅ D₁ D₂

theorem tripleWindows (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a)
    (ki : succ k i) (ij : succ i j) (jl : succ j l) (ia : i ∈ a)
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ priv₀ priv₁ local₀ local₁ local₂ local₃)
    (seed : TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂) (both' : BothExtensions w a L W i j c₀ c₁ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D₂)
    (left : PostCopy w a L W k i j l p₂ e₂ D₀) (right' : PostCopy w a L W k i j l p₃ e₃ D₁) :
    TripleWindows w a L W X B E I z o N k i j l c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ := by
  have below := seed.left.1.trans seed.right.1.symm
  have rd := (chart.space _).mp seed.in₀
  have rt := (chart.space _).mp seed.in₁
  have rm := (chart.space _).mp seed.in₂
  obtain ⟨U,act,_⟩ := identityAction H w a L W
  exact ⟨seed,left,right',both',
    startsWith H trees num bank chart mask pair' ka below rd rt act (fun _ _ u' v' => u'.below H trees v' ka
      (fun _ _ _ _ => Iff.rfl) below),
    outerWindows H trees num bank chart mask pair' ka below ki ij jl ia left right',
    typedWindows H trees num bank chart mask pair' ka seed.left.1 ki ij ia pat.out₀ pat.mid₀
      rd rm seed.left both'.1,
    typedWindows H trees num bank chart mask pair' ka seed.right.1 ki ij ia pat.out₁ pat.mid₁
      rt rm seed.right both'.2⟩

end IU4102.Native
