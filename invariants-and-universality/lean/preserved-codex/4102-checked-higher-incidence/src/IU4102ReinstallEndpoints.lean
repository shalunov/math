import IU4102RetainOtherRows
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



/-- The second stream retains exactly the ranks at or above k other than
k itself. Its lower ranks come from the first stream, before and after. -/
theorem IndependentChart.reinstall (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (off : OffRank w I z o N k S)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (ha : ord a) (ka : k ∈ a) (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (ch : ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂)
    (rx : val u r x) (ry : val v r y) (rd : val p₄ r D₀) (rt : val p₅ r D₁)
    (sl : val u s l) (sm : val v s m)
    (jl : FixedHead w x S y₀ l) (jm : FixedHead w y S y₁ m)
    (al : AlignedDigits w I z o N k h₀ y₀ b) (ar : AlignedDigits w I z o N k h₁ y₁ b)
    (bx₀ : val u₀ b x₀) (bx₁ : val u₁ b x₁) :
    val p₄ s x₀ ∧ val p₅ s x₁ := by
  have prod := pair'.splice.product
  obtain ⟨x',rx',xd⟩ := (pair'.fst r D₀).mp rd
  cases unique prod.fst rx rx'
  obtain ⟨D,yd⟩ := total chart.fn (typed prod.snd ry).2
  obtain ⟨_,before⟩ := pair'.evaluate H hw num bank chart mask (ha.1 k ka) rx ry xd yd
  obtain ⟨pre,post⟩ := before D₁ rt
  obtain ⟨Z,lz⟩ := total chart.fn jl.1
  obtain ⟨T,mt⟩ := total chart.fn jm.1
  cases chart.installed H hw num bank off ch.left ka xd lz jl al bx₀
  obtain ⟨sz,after'⟩ := pair'.evaluate H hw num bank chart mask (ha.1 k ka) sl sm lz mt
  obtain ⟨Y,sy⟩ := total pair'.graphs.2 (typed prod.fst sl).1
  obtain ⟨low,high⟩ := after' Y sy
  have lpre := low.symm.trans ((ch.left.before H bx₀).symm.trans (pre.trans (ch.right.before H bx₁)))
  have rY := (chart.space Y).mp (typed pair'.graphs.2 sy).2
  have r₁ := (chart.space x₁).mp (typed ch.right.chart bx₁).2
  have eq : Y = x₁ := by
    apply graphValUnique H rY.family r₁.family
    intro i f
    by_cases ia : i ∈ a
    · by_cases ik : i ∈ k
      · exact lpre i ik f
      refine (high i ia ik f).symm.trans ?_
      by_cases same : i = k
      · subst i
        exact (ar.insert off jm).atRank H hw num bank chart ch.right ka mt bx₁ f
      exact (chart.offRank H hw num bank off yd mt jm ia same f).symm.trans
        ((post i ia ik f).trans (ch.right.away bx₁ same f))
    exact iff_of_false (fun h' => ia (typed rY.family h').1) (fun h' => ia (typed r₁.family h').1)
  exact ⟨sz,eq ▸ sy⟩

end IU4102.Native
