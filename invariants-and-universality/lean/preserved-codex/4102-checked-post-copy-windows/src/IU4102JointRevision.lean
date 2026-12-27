import IU4102PreserveMember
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



theorem TreeAction.injectiveGroups (act : TreeAction w a L W U)
    (ge : maps e w w) (single : inj e) (j : V) : Respects j U U (InGroup e) := by
  intro m n r b mn rb
  constructor
  · rintro ⟨v,mv,rv⟩
    cases single _ _ _ mv rv
    cases act.single mn rb
    obtain ⟨l,nl⟩ := total ge (act.types mn).2.2
    exact ⟨l,nl,nl⟩
  rintro ⟨v,nv,bv⟩
  cases single _ _ _ nv bv
  cases act.distinct mn rb
  obtain ⟨l,ml⟩ := total ge (act.types mn).2.1
  exact ⟨l,ml,ml⟩

/-- The extra row needs no commutation assumption on descendants.
On the middle side its class map is injective, by the private flag. -/
theorem JointBanks.reviseRight (trees : AddressTrees w a L W)
    (ki : succ k i) (ia : i ∈ a)
    (mid : PairSide w a L W k i j c₁ p₁ q₁ e₁ True local₁)
    (old : JointBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₀ U₁)
    (rev : Revision w a L W i S U₁ U₂) (keep : HoldsClass i p₁ U₁ U₂) :
    JointBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₀ U₂ := by
  have below := rev.weaken ((ordMember trees.height ia).1 k (succMem ki))
  have same := rev.before k (succMem ki)
  have left : HoldsClass i p₀ U₀ U₀ := fun x _ xy => ⟨x,xy,fun _ => Iff.rfl⟩
  have inj' := mid.extra.unique (fun h' => h'.1 trivial)
  exact ⟨old.left,rev.per,fun l lk x y => (old.prefixBank l lk x y).trans (below.before l lk x y),
    fun m n r b mn rb => old.common m n r b mn ((same _ _).mpr rb),old.common₀,
    fun m n r b mn rb => old.common₁ m n r b ((same _ _).mpr mn) ((same _ _).mpr rb),
    old.group₀,keep.groups old.group₁,left.members keep old.members,old.members₀,
    keep.members keep old.members₁,old.extra₀,rev.per.injectiveGroups mid.extra.labels inj' j⟩

end IU4102.Native
