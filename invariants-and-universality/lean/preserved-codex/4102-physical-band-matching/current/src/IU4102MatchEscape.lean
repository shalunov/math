import IU4102MatchOpposing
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


/-- A genuine typed reach outside any prescribed split-only middle chart.
    The marked word is kept literally. The separating bit is certified by
    an actual position in the column bank. -/

def EscapesSplit (w a I z o N X k i r D₂ Z : V) : Prop :=
  ∃ t d, d ∈ w ∧ ¬ (LinkBit Z i t r ↔ LinkBit D₂ i t r) ∧
    ∀ h q x Y, SplitChart w I z o a D₂ k h X q → val q x Y → ¬ Near w I z o N d Z Y

theorem escapeAt (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (ki : succ k i) (ia : i ∈ a) (tw : t ∈ w) (rw : r ∈ w)
    (raw : RawAddressData w a Z) (apart : ¬ (LinkBit Z i t r ↔ LinkBit D₂ i t r)) :
    EscapesSplit w a I z o N X k i r D₂ Z := by
  obtain ⟨j,pos⟩ := bank.position H hw num ia tw rw
  obtain ⟨d,dw,jd⟩ := hw.1.2 _ (pos.extent bank).1
  refine ⟨t,d,dw,apart,?_⟩
  intro h q x Y ch xy near
  have ik : i ≠ k := by
    rintro rfl
    exact irref H _ (succMem ki)
  have same := ch.link xy ik t r
  have rawY : RawAddressData w a Y := (chart.space _).mp (typed ch.chart xy).2
  exact apart ((near.keepsLink raw rawY bank ki (succMem jd) pos).trans same.symm)

set_option maxHeartbeats 1100000 in
theorem MiddleExtension.outside (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (test : MiddleExtension w a L W i j c₀ p₀ p₁ p₃ q₃ q₁ D₂)
    (seed : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D₀ D₂)
    (joint : JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U₁)
    (win : PairWindow w a L W I z o N k p₄ p₅ D₀ D₂ S₀ S₁ U₀ U₁ Y₀ Y₂ s d)
    (marks : MarkBank w a L W S₁)
    (rw : r ∈ w) (aside : ¬ Incident c₀ r) :
    ∃ T U₂ Y₃ s', MarkBank w a L W T ∧ IncludesMarks S₁ T ∧
      Revision w a L W i S₁ U₁ U₂ ∧ JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U₂ ∧
      TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ Y₀ Y₃ ∧ SameWord s s' d ∧
      PairWindow w a L W I z o N k p₄ p₅ D₀ D₂ S₀ T U₀ U₂ Y₀ Y₃ s' d ∧
      EscapesSplit w a I z o N X k i r D₂ Y₃ := by
  have hw := trees.nats
  have ka := trees.height.1 _ ia _ (succMem ki)
  obtain ⟨b,bw,free⟩ := marks.freeAfter H trees joint.right ia
  obtain ⟨U₂,Y₃,_,_,_,rev,_,joint',mv,ok,_,_,_,_,_,_,_,sep⟩ :=
    test.opposite H trees ki ij ia wing mid seed joint win.move₀ win.move₁ marks bw
      (free b (irref H b)) bw rw aside (LinkBit D₂ i b r)
  have near := win.win₁.near H win.move₁ mv rev.keep
  have same : Near w I z o N d Y₀ Y₀ := by
    intro _ _ _ _ _ _ _ _ l r
    cases win.move₀.target.cellUnique l r
    exact ⟨Iff.rfl,fun _ _ => Iff.rfl⟩
  obtain ⟨s',_,word,sy,sz⟩ := pair'.reopen H hw num bank chart mask (trees.height.1 _ ka)
    win.code₀ win.code₁ (typed pair'.graphs.1 win.code₀).2 ((chart.space _).mpr mv.target)
    ok.1 win.length same near
  obtain ⟨T,mt,inc,rec'⟩ := marks.recordWindow H trees num bank mv win.length
  exact ⟨T,U₂,Y₃,s',mt,inc,rev,joint',ok,word,
    ⟨sy,sz,win.move₀,mv,joint'.prefixBank,win.closed₀,mt.1,win.length,win.win₀,rec'⟩,
    escapeAt H hw num bank chart ki ia bw rw mv.target sep⟩


end IU4102.Native
