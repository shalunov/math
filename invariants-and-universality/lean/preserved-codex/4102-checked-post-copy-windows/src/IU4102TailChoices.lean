import IU4102TargetSegment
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



def IncidentLevel (a k i j l x y : V) : Prop :=
  (x = k ∧ y = i) ∨ (x = i ∧ y = j) ∨ (x = j ∧ y = l ∧ j ∈ a)

def Fits (a k x y t d h g Y : V) : Prop :=
  (x = k → ∃ v, rel Y k t v ∧ PayloadRequest k d h v) ∧
  (x ≠ k → ReadsDown Y x t d h) ∧ (y ∈ a → ReadsUp Y y t d g)

def FreshAt (p e k i x m b : V) : Prop :=
  m ∉ b ∧ (x ≠ k → ∃ r, r ∉ b ∧ (x = i → val p m r) ∧ (x ≠ i → val e m r))

def TailChoices (w a L W k i j l p e D S U : V) : Prop :=
  ∀ x y d, IncidentLevel a k i j l x y → d ∈ w → ∃ bound, bound ∈ w ∧
    ∀ t b h g, t ∈ w → t ∉ bound → b ∈ w → maps h w w → maps g w w →
    ∃ U' m, Revision w a L W k S U U' ∧ rel U' x m t ∧ FreshAt p e k i x m b ∧
      ∀ Y, DiagramMove w a L W U' D Y → Fits a k x y t d h g Y

theorem PostCopy.tails (H : ZF V) (trees : AddressTrees w a L W)
    (ki : succ k i) (ij : succ i j) (jl : succ j l) (ia : i ∈ a)
    (old : TreeAction w a L W U) (marks : MarkBank w a L W S)
    (trials : PostCopy w a L W k i j l p e D) : TailChoices w a L W k i j l p e D S U := by
  intro x y d avail dw
  have ka := trees.height.1 i ia _ (succMem ki)
  have xa : x ∈ a := by
    rcases avail with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_,ja⟩
    · exact ka
    · exact ia
    exact ja
  obtain ⟨T,mt,inc,cover⟩ := marks.segment H trees old y dw
  obtain ⟨bound,bd,free⟩ := mt.freeAfter H trees old xa
  refine ⟨bound,bd,?_⟩
  intro t b h g tw tb bw gh gg
  have change := trials.change H trees ki ij jl ia old mt
  have sub' := (ordMember trees.height ia).1 k (succMem ki)
  have ik : i ≠ k := by intro eq; subst k; exact noSelfMem H i (succMem ki)
  rcases avail with ⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey,ja⟩
  · subst x y
    obtain ⟨V',m,rev,at',fresh,read⟩ := change.1 _ _ _ _ _ tw (free _ tb) bw dw gh gg
    refine ⟨V',m,rev.restrictMarks inc,at',⟨fresh,fun bad => (bad rfl).elim⟩,?_⟩
    intro Y move
    obtain ⟨payload,up⟩ := read _ move
    exact ⟨fun _ => payload,fun bad => (bad rfl).elim,fun ha => up.every (cover ha)⟩
  · subst x y
    obtain ⟨V',m,r,rev,at',fresh,mr,rb,read⟩ := change.2.1 _ _ _ _ _ tw (free _ tb) bw dw gh gg
    refine ⟨V',m,(rev.weaken sub').restrictMarks inc,at',
      ⟨fresh,fun _ => ⟨r,rb,fun _ => mr,fun bad => (bad rfl).elim⟩⟩,?_⟩
    intro Y move
    obtain ⟨down,up⟩ := read _ move
    exact ⟨fun eq => (ik eq).elim,fun _ => down,fun ha => (up ha).every (cover ha)⟩
  subst x y
  have ji : j ≠ i := by intro eq; subst j; exact noSelfMem H i (succMem ij)
  have kj := (ordMember trees.height ja).1 i (succMem ij) k (succMem ki)
  have jk : j ≠ k := by intro eq; subst j; exact noSelfMem H k kj
  obtain ⟨V',m,r,rev,at',fresh,mr,rb,read⟩ := change.2.2 ja _ _ _ _ _ tw (free _ tb) bw dw gh gg
  refine ⟨V',m,(rev.weaken ((ordMember trees.height ja).1 k kj)).restrictMarks inc,at',
    ⟨fresh,fun _ => ⟨r,rb,fun eq => (ji eq).elim,fun _ => mr⟩⟩,?_⟩
  intro Y move
  obtain ⟨down,up⟩ := read _ move
  exact ⟨fun eq => (jk eq).elim,fun _ => down,fun ha => (up ha).every (cover ha)⟩

end IU4102.Native
