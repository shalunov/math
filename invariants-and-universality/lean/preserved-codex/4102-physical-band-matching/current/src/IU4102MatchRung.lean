import IU4102MatchLimit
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


def PositionsThrough (N d S : V) : Prop := ∀ i m, row S i m ↔ ∃ b, rel N i m b ∧ b ∈ d

theorem DiagramMove.rungSupport (H : ZF V) (trees : AddressTrees w a L W)
    (bank : ColumnBank w a I z o e N) (mv : DiagramMove w a L W U D Y)
    (ia : i ∈ a) (tw : t ∈ w) (nw : n ∈ w) :
    ∃ d, d ∈ w ∧ ∀ S, PositionsThrough N d S → RecordedCell w L W S U D i t n := by
  have hw := trees.nats
  obtain ⟨m,mt⟩ := mv.per.ontoAt ia tw
  obtain ⟨b,mb⟩ := bank.slot ia (mv.per.types mt).2.1
  have bw := (bank.typeOf mb).2.2
  by_cases pred : ∃ k, succ k i
  · obtain ⟨k,ki⟩ := pred
    have ka := trees.height.1 _ ia _ (succMem ki)
    obtain ⟨l,ln⟩ := mv.per.ontoAt ka nw
    obtain ⟨c,lc⟩ := bank.slot ka (mv.per.types ln).2.1
    obtain ⟨d,dw,bd,cd⟩ := twoDigits H hw bw (bank.typeOf lc).2.2
    refine ⟨d,dw,?_⟩
    intro S cover
    refine ⟨m,(cover _ _).mpr ⟨b,mb,bd⟩,mt,?_,fun li => (li.2 ⟨k,ki⟩).elim⟩
    intro r ri
    cases predEq H ki ri
    exact ⟨l,(cover _ _).mpr ⟨c,lc,cd⟩,ln⟩
  have no (S r : V) (ri : succ r i) : MarkedTarget S U r n := (pred ⟨r,ri⟩).elim
  obtain ⟨p,mp⟩ := mv.source.cellAt ia (mv.per.types mt).2.1
  by_cases loc : ∃ r l, PhysicalLocation w L W i p n r l
  · obtain ⟨r,l,pl⟩ := loc
    have ty : r ∈ a ∧ l ∈ w := by
      obtain ⟨_,_,⟨f,if',fr⟩,_,rg,bl⟩ := pl
      have ri : r ∈ i := by
        rcases trees.ladders.2 i f if' with ⟨gf,_⟩|⟨gf,_⟩ <;> exact (typed gf fr).2
      obtain ⟨h,_,nh⟩ := hw.1.2 _ nw
      obtain ⟨_,rg',gg,_⟩ := trees.words.slots i n r h ia ⟨f,if',fr⟩ nh
      cases trees.words.distinct r _ _ rg rg'
      exact ⟨trees.height.1 i ia r ri,(typed gg bl).2⟩
    obtain ⟨c,lc⟩ := bank.slot ty.1 ty.2
    obtain ⟨d,dw,bd,cd⟩ := twoDigits H hw bw (bank.typeOf lc).2.2
    refine ⟨d,dw,?_⟩
    intro S cover
    refine ⟨m,(cover _ _).mpr ⟨b,mb,bd⟩,mt,no S,?_⟩
    intro _ q mq j v jv
    cases mv.source.cellUnique mp mq
    obtain ⟨rfl,rfl⟩ := physicalLocationUnique H hw trees.ladders (trees.wordBank ia) pl jv
    exact (cover _ _).mpr ⟨c,lc,cd⟩
  obtain ⟨d,dw,bd⟩ := hw.1.2 b bw
  refine ⟨d,dw,?_⟩
  intro S cover
  refine ⟨m,(cover _ _).mpr ⟨b,mb,succMem bd⟩,mt,no S,?_⟩
  intro _ q mq j v jv
  cases mv.source.cellUnique mp mq
  exact (loc ⟨j,v,jv⟩).elim

theorem PhysicalChart.extNear (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (dx : D ∈ X) (yx : Y ∈ X) (near : Near w I z o N w D Y) : D = Y := by
  obtain ⟨x,xd⟩ := chart.onto H hw num bank _ dx
  obtain ⟨y,yy⟩ := chart.onto H hw num bank _ yx
  exact chart.same H hw num bank xd yy ((chart.near H hw num bank xd yy w).mp near)


end IU4102.Native
