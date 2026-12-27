import IU4102OuterWindows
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



def MiddleWindows (w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ p₁ p₃ q₃ q₁ p₄ p₅ D₀ D₂ : V) : Prop :=
  ∀ S₀ S₁ U₀ U₁ Y₀ Y₁ r b, PairWindow w a L W I z o N k p₄ p₅ D₀ D₂ S₀ S₁ U₀ U₁ Y₀ Y₁ r b →
    JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U₁ → MarkBank w a L W S₁ →
    ∀ d, d ∈ w → ∃ bound, bound ∈ w ∧
    ∀ t c h g, t ∈ w → t ∉ bound → c ∈ w → maps h w w → maps g w w →
      ∃ U₂ m l n Y₂ Y₃ s, PairWindow w a L W I z o N k p₄ p₅ D₀ D₂ S₀ S₁ U₀ U₂ Y₂ Y₃ s b ∧ maps s w w ∧ SameWord r s b ∧
        JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U₂ ∧ TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ Y₂ Y₃ ∧ Revision w a L W i S₁ U₁ U₂ ∧ HoldsClass i p₀ U₁ U₂ ∧
        rel U₂ i m t ∧ m ∉ c ∧ l ∉ c ∧ n ∉ c ∧ val p₁ m l ∧ MemberPair p₃ p₁ q₃ q₁ n m ∧
        (∀ r' v, r' ∈ d → val h r' v → ¬ Incident c₀ r' → (LinkBit Y₃ i t r' ↔ void v)) ∧
        (∀ r', r' ∈ w → Incident c₀ r' → (LinkBit Y₃ i t r' ↔ LinkBit Y₁ i t r')) ∧
        (j ∈ a → ReadsUp Y₃ j t d g)

theorem middleWindows (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a)
    (below : RawBelow D₀ D₂ k) (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (out : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (typed' : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D₀ D₂) (reach : MiddleExtension w a L W i j c₀ p₀ p₁ p₃ q₃ q₁ D₂) :
    MiddleWindows w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ p₁ p₃ q₃ q₁ p₄ p₅ D₀ D₂ := by
  intro S₀ S₁ U₀ U₁ Y₀ Y₁ r b old joint marks d dw
  obtain ⟨T,mt,inc,cover⟩ := marks.segment H trees joint.right j dw
  obtain ⟨bound,bd,free⟩ := mt.freeAfter H trees joint.right ia
  refine ⟨bound,bd,?_⟩
  intro t c h g' tw tb cw gh gg
  obtain ⟨U₂,m,l,n,rev,hold,at',mb,lb,nb,ml,nm,read⟩ :=
    reach.change H trees ki ij ia mid.classes old.move₁ mt joint.common₁ tw (free _ tb) cw dw gh gg
  have keep := rev.restrictMarks inc
  have joint' := joint.reviseRight trees ki ia mid keep hold
  have sub' := (ordMember trees.height ia).1 k (succMem ki)
  obtain ⟨Y₂,Y₃,s,new',gs,rs⟩ := old.revise H trees num bank chart mask pair' ka below (joint.left.still k S₀) (keep.weaken sub')
  have typed'' := joint'.transport H trees ka ki ij out mid new'.move₀ new'.move₁ typed'
  obtain ⟨down,same,up⟩ := read Y₃ new'.move₁
  exact ⟨U₂,m,l,n,Y₂,Y₃,s,new',gs,rs,joint',typed'',keep,hold,at',mb,lb,nb,ml,nm,down,same,
    fun ja => (up ja).every (cover ja)⟩

end IU4102.Native
