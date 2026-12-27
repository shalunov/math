import IU4102IndependentSections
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


theorem AlignedDigits.atRank (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (ch : SplitChart w I z o a D₀ k h X u) (ka : k ∈ a)
    (xd : val p x D) (yt : val u y T) (al : AlignedDigits w I z o N k h x y) :
    ∀ f, val D k f ↔ val T k f := by
  have rd := (chart.space D).mp (typed chart.fn xd).2
  have rt := (chart.space T).mp (typed ch.chart yt).2
  apply rawByCells H rd rt ka
  intro m v mw mv
  obtain ⟨b,mb⟩ := bank.slot ka mw
  obtain ⟨l,ml⟩ := total ch.slots mw
  have eq (n t : V) (nw : n ∈ w) : TrialDigit w I z o x b n t ↔ TrialDigit w I z o y l n t :=
    al.trials H hw num bank ch.slots mb ml nw t
  have zero (n : V) (nw : n ∈ w) : ZeroTrial w I z o x b n ↔ ZeroTrial w I z o y l n :=
    ⟨fun ⟨t,h',z'⟩ => ⟨t,(eq n t nw).mp h',z'⟩,
      fun ⟨t,h',z'⟩ => ⟨t,(eq n t nw).mpr h',z'⟩⟩
  apply (ch.atSlot ka yt ml).mpr
  rcases (chart.cell bank xd mb).mp mv with ⟨zi,gv,test⟩|⟨si,test⟩|⟨li,gv,test⟩
  · refine .inl ⟨zi,gv,fun n t => (test n t).trans ?_⟩
    by_cases nw : n ∈ w
    · unfold TrialBit
      rw [zero n nw]
    exact iff_of_false (fun e' => nw e'.1) (fun e' => nw e'.1)
  · refine .inr (.inl ⟨si,fun n => (test n).trans ?_⟩)
    by_cases nw : n ∈ w
    · rw [zero n nw]
    exact iff_of_false (fun e' => nw e'.1) (fun e' => nw e'.1)
  · refine .inr (.inr ⟨li,gv,fun n t => (test n t).trans ?_⟩)
    by_cases nw : n ∈ w
    · rw [eq n t nw]
    exact iff_of_false (fun e' => nw e'.1) (fun e' => nw e'.1)

theorem lastRankEq (H : ZF V) (top : succ k a)
    (rd : RawAddressData w a D) (rt : RawAddressData w a T) (pre : RawBelow D T k)
    (atK : ∀ f, val D k f ↔ val T k f) : D = T := by
  apply graphValUnique H rd.family rt.family
  intro i f
  by_cases ia : i ∈ a
  · rcases (top i).mp ia with ik|rfl
    · exact pre i ik f
    exact atK f
  exact iff_of_false (fun id' => ia (typed rd.family id').1) (fun it => ia (typed rt.family it).1)

theorem IndependentChart.lastTransfer (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j) (ha : ord a) (top : succ k a)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ch : ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂)
    (xd : val p x D) (pre₀ : RawBelow D D₀ k) (pre₁ : RawBelow D D₁ k)
    (rl : val u r l) (ry : val v r y) (eq : SameWord x l S')
    (al : AlignedDigits w I z o N k h₀ l b) (ar : AlignedDigits w I z o N k h₁ y b)
    (left : val u₀ b x₀) (right' : val u₁ b x₁) :
    val p₄ r x₀ ∧ val p₅ r x₁ := by
  have prod := pair'.splice.product
  have ka := succMem top
  obtain ⟨D',ld⟩ := total chart.fn (typed prod.fst rl).2
  obtain ⟨T,yt⟩ := total chart.fn (typed prod.snd ry).2
  obtain ⟨rd,ev⟩ := pair'.evaluate H hw num bank chart mask (ha.1 k ka) rl ry ld yt
  obtain ⟨T',rt⟩ := total pair'.graphs.2 (typed prod.fst rl).1
  obtain ⟨low,high⟩ := ev T' rt
  have pre : RawBelow D D' k := by
    intro i ik
    apply chart.retain H hw num bank xd ld (ha.1 k ka i ik)
    exact fun j _ _ d pos => eq j d ((pos.head num bank mask).mpr ik)
  have l₀ := pre.symm.trans (pre₀.trans (ch.left.before H left))
  have l₁ := low.symm.trans (pre.symm.trans (pre₁.trans (ch.right.before H right')))
  have lEq := lastRankEq H top ((chart.space D').mp (typed chart.fn ld).2)
    ((chart.space x₀).mp (typed ch.left.chart left).2) l₀ (al.atRank H hw num bank chart ch.left ka ld left)
  have kEq := ar.atRank H hw num bank chart ch.right ka yt right'
  have rEq := lastRankEq H top ((chart.space T').mp (typed pair'.graphs.2 rt).2)
    ((chart.space x₁).mp (typed ch.right.chart right').2) l₁
    (fun f => (high k ka (noSelfMem H k) f).symm.trans (kEq f))
  exact ⟨lEq ▸ rd,rEq ▸ rt⟩

end IU4102.Native
