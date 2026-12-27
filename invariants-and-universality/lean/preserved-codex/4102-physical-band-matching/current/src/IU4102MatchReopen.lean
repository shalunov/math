import IU4102MatchOpen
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

theorem AdjacentVariation.transfer (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a)
    (variation : AdjacentVariation w a L W I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ p₄ p₅ D₀ D₂ r)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) :
    AdjacentVariation w a L W I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ D₀ D₂ r := by
  intro S₀ S₁ U₀ U₁ Y₀ Y₂ s d joint win marks
  have yx := (typed full.graphs.1 win.code₀).2
  have zx := (typed full.graphs.2 win.code₁).2
  have fits := (full.exactRange Y₀ Y₂).mp ⟨s,win.code₀,win.code₁⟩
  obtain ⟨b,by₀,by₂⟩ := (pair'.coverage H trees.nats num bank chart mask (trees.height.1 _ ka)
    Y₀ Y₂).mpr ⟨yx,zx,fits.2.2.1⟩
  obtain ⟨T,U₂,Y₃,b',mt,inc,rev,joint',ok,same,out,sep⟩ :=
    variation S₀ S₁ U₀ U₁ Y₀ Y₂ b d joint
      ⟨by₀,by₂,win.move₀,win.move₁,win.prefixEq,win.closed₀,win.closed₁,
        win.length,win.win₀,win.win₁⟩ marks
  obtain ⟨near₀,near₁⟩ := pair'.nearPair H trees.nats num bank chart
    by₀ by₂ out.code₀ out.code₁ win.length same
  obtain ⟨s',_,eq,read₀,read₁⟩ := full.reopen _ _ _ _ _ _ win.code₀ win.code₁ yx
    (typed pair'.graphs.2 out.code₁).2 ok win.length near₀ near₁
  exact ⟨T,U₂,Y₃,s',mt,inc,rev,joint',ok,eq,⟨read₀,read₁,out.move₀,out.move₁,
    out.prefixEq,out.closed₀,out.closed₁,out.length,out.win₀,out.win₁⟩,sep⟩

end IU4102.Native
