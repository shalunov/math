import IU4102MatchLift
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


theorem PhysicalChart.restore (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (xD : val p x D) (yY : val p y Y)
    (near : Near w I z o N b D Y) (patch : FixedHead w x b y t) : val p t Y := by
  obtain ⟨Z,tZ⟩ := total chart.fn patch.1
  have eq : Y = Z := by
    apply chart.same H hw num bank yY tZ
    intro j jw
    by_cases jb : j ∈ b
    · have hp := (chart.near H hw num bank xD yY b).mp near j jb
      exact hp.symm.trans (digitProfileOfVal (fun v => patch.head j v jb))
    exact digitProfileOfVal (fun v => (patch.tail jb v).symm)
  exact eq.symm ▸ tZ

theorem IndependentChart.restore (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (zk : void k) (dw : d ∈ w)
    (sx : val u s x) (sy : val v s y)
    (sd : val p₄ s D₀) (st : val p₅ s D₁)
    (left : Near w I z o N d D₀ Y₀) (right' : Near w I z o N d D₁ Y₁)
    (rq : val p₄ r Y₀) (rr : val p₅ r Y₁) :
    ∃ t, maps t w w ∧ SameWord s t d ∧ PatchPair w u v d x y r t ∧
      val p₄ t Y₀ ∧ val p₅ t Y₁ := by
  have prod := pair'.splice.product
  obtain ⟨x',sx',xd⟩ := (pair'.fst _ _).mp sd
  cases unique prod.fst sx sx'
  have yd := (pair'.emptySplice H mask zk sx sy _).mp st
  obtain ⟨l,rl,lp⟩ := (pair'.fst _ _).mp rq
  obtain ⟨m,rm⟩ := total prod.snd (typed prod.fst rl).1
  have mp := (pair'.emptySplice H mask zk rl rm _).mp rr
  obtain ⟨l',gl,get⟩ := fixedHead H (typed prod.fst sx).2 d (typed prod.fst rl).2
  obtain ⟨m',gm,get'⟩ := fixedHead H (typed prod.snd sy).2 d (typed prod.snd rm).2
  have fix₀ := (get _).mpr rfl
  have fix₁ := (get' _).mpr rfl
  obtain ⟨t,tl,tm⟩ := prod.pair _ _ gl gm
  exact ⟨t,(typed prod.fst tl).1,
    (prod.prefixEq _ _ _ _ _ _ _ sx sy tl tm dw).mpr ⟨fix₀.head,fix₁.head⟩,
    ⟨l,m,l',m',rl,rm,tl,tm,fix₀,fix₁⟩,
    (pair'.fst _ _).mpr ⟨l',tl,chart.restore H hw num bank xd lp left fix₀⟩,
    (pair'.emptySplice H mask zk tl tm _).mpr (chart.restore H hw num bank yd mp right' fix₁)⟩

theorem Grows.bothWays (gr : Grows w a L W S U T U') (way : BothWays S U i x y) :
    BothWays T U' i x y := ⟨gr.2.2.1 _ _ way.1,gr.retain way.2⟩


end IU4102.Native
