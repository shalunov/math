import IU4102MatchEdit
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

theorem BaseEdit.bits (ed : BaseEdit w a k n v D Y) (ik : i ≠ k) (m l : V) :
    LinkBit D i m l ↔ LinkBit Y i m l := by
  constructor
  · rintro ⟨b,⟨g,ig,mb⟩,lb⟩
    exact ⟨b,⟨g,(ed.other _ (typed ed.old.family ig).1 ik g).mp ig,mb⟩,lb⟩
  rintro ⟨b,⟨g,ig,mb⟩,lb⟩
  exact ⟨b,⟨g,(ed.other _ (typed ed.edited.family ig).1 ik g).mpr ig,mb⟩,lb⟩

theorem BaseEdit.shared (H : ZF V) (zk : void k) (ka : k ∈ a)
    (left : BaseEdit w a k n v D Y) (right' : BaseEdit w a k n v T Z)
    (mw : m ∈ w) (lw : l ∈ w) (same : ∀ x, rel D k m x ↔ rel T k l x) :
    ∀ x, rel Y k m x ↔ rel Z k l x := by
  obtain ⟨p,mp⟩ := left.old.cellAt ka mw
  have lp := (same p).mp mp
  obtain ⟨x,mx⟩ := left.edited.cellAt ka mw
  obtain ⟨y,ly⟩ := right'.edited.cellAt ka lw
  have shape {Y r t : V} (rd : RawAddressData w a Y) (rt : rel Y k r t) :
      CellShape w k t := by
    obtain ⟨f,kf,ft⟩ := rt
    exact (typed (rd.roster kf) ft).2
  have eq : x = y := by
    apply cellDetermined H (shape left.edited mx) (shape right'.edited ly)
    intro b bw
    refine ⟨?_,fun lim' => (lim'.1 zk).elim⟩
    by_cases bn : b = n
    · cases bn
      exact (left.setBit _ _ mx).trans (right'.setBit _ _ ly).symm
    exact (left.kept _ _ _ mp mx _ bw bn).symm.trans (right'.kept _ _ _ lp ly _ bw bn)
  cases eq
  exact fun _ => ⟨fun h => left.edited.cellUnique mx h ▸ ly,
    fun h => right'.edited.cellUnique ly h ▸ mx⟩

theorem BaseEdit.pair (H : ZF V) (zk : void k) (ka : k ∈ a) (ki : succ k i) (ij : succ i j)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂) (left : BaseEdit w a k n v D Y) (right' : BaseEdit w a k n v T Z)
    (ok : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D T) : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ Y Z := by
  have ik : i ≠ k := by
    rintro rfl
    exact zk _ (succMem ki)
  have jk : j ≠ k := fun h => zk i (h ▸ succMem ij)
  obtain ⟨_,common,b₀,b₁,cross,g₀,g₁⟩ := ok
  refine ⟨fun _ h => (zk _ h).elim,?_,?_,?_,?_,?_,?_⟩
  · intro m l sh
    obtain ⟨mw,lw⟩ := sh.types wing.common mid.common
    exact left.shared H zk ka right' mw lw (common _ _ sh)
  · intro m l b h h'
    exact (left.bits ik m b).symm.trans ((b₀ _ _ _ h h').trans (left.bits ik l b))
  · intro m l b h h'
    exact (right'.bits ik m b).symm.trans ((b₁ _ _ _ h h').trans (right'.bits ik l b))
  · intro m l b c h h'
    exact (left.bits ik m b).symm.trans ((cross _ _ _ _ h h').trans (right'.bits ik l c))
  · intro m l b h h'
    exact (left.bits jk m b).symm.trans ((g₀ _ _ _ h h').trans (left.bits jk l b))
  intro m l b h h'
  exact (right'.bits jk m b).symm.trans ((g₁ _ _ _ h h').trans (right'.bits jk l b))

end IU4102.Native
