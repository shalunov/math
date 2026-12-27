import IU4102AncestorClosure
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



theorem MarkBank.recordCell (H : ZF V) (trees : AddressTrees w a L W)
    (old : MarkBank w a L W S) (move : DiagramMove w a L W U D Y)
    (ia : i ∈ a) (tw : t ∈ w) (nw : n ∈ w) :
    ∃ T, MarkBank w a L W T ∧ IncludesMarks S T ∧ RecordedCell w L W T U D i t n := by
  obtain ⟨T,bt,inc,m,sm,mt⟩ := old.closeTarget H trees move.per ia tw
  by_cases h : ∃ j, succ j i
  · obtain ⟨j,ji⟩ := h
    obtain ⟨T',bt',it,mark⟩ := bt.closeTarget H trees move.per (trees.height.1 i ia j (succMem ji)) nw
    refine ⟨T',bt',inc.chain it,m,it i m sm,mt,?_,fun li => (li.2 ⟨j,ji⟩).elim⟩
    intro l sl
    cases predEq H ji sl
    exact mark
  have low : ∀ T' j, succ j i → MarkedTarget T' U j n := fun _ j ji => (h ⟨j,ji⟩).elim
  by_cases loc : ∃ p r l, rel D i m p ∧ PhysicalLocation w L W i p n r l
  · obtain ⟨p,r,l,mp,pl⟩ := loc
    have types : r ∈ a ∧ l ∈ w := by
      obtain ⟨b,g,nr,_,rg,bl⟩ := pl
      obtain ⟨f,if',fr⟩ := nr
      have ri : r ∈ i := by
        rcases trees.ladders.2 i f if' with ⟨gf,_⟩|⟨gf,_⟩
        · exact (typed gf fr).2
        exact (typed gf fr).2
      obtain ⟨d,_,nd⟩ := trees.nats.1.2 _ nw
      obtain ⟨g',rg',gg,_⟩ := trees.words.slots i n r d ia ⟨f,if',fr⟩ nd
      cases trees.words.distinct r _ _ rg rg'
      exact ⟨trees.height.1 i ia r ri,(typed gg bl).2⟩
    obtain ⟨T',bt',it,mark⟩ := bt.closeSlot H trees types.1 _ types.2
    refine ⟨T',bt',inc.chain it,m,it i m sm,mt,low T',?_⟩
    intro _ q mq j d qd
    cases move.source.cellUnique mp mq
    obtain ⟨rfl,rfl⟩ := physicalLocationUnique H trees.nats trees.ladders (trees.wordBank ia) pl qd
    exact mark
  exact ⟨T,bt,inc,m,sm,mt,low T,fun _ p mp r l pl => (loc ⟨p,r,l,mp,pl⟩).elim⟩

theorem RecordedCell.enlarge (inc : IncludesMarks S T) (rec' : RecordedCell w L W S U D i t n) :
    RecordedCell w L W T U D i t n := by
  obtain ⟨m,sm,mt,down,path⟩ := rec'
  refine ⟨m,inc _ _ sm,mt,?_,fun li p mp r l pl => inc _ _ (path li p mp r l pl)⟩
  intro j ji
  obtain ⟨l,sl,ln⟩ := down j ji
  exact ⟨l,inc _ _ sl,ln⟩

end IU4102.Native
