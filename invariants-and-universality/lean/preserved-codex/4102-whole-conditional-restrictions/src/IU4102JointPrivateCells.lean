import IU4102JointEndMask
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

theorem EndMask.cell (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (labels : TripleLabels w c₀ c₁ c₃ c₄ f₂ g₀ g₁ h₀ h₁) (mask : EndMask w I z o N k h₀ h₁ S) (away₀ : ApartRows c₀ c₂) (away₁ : ApartRows c₁ c₂)
    (ka : k ∈ a) (zk : void k) (raw : RawAddressData w a D) (raw' : RawAddressData w a T)
    (old : LabelRead w I z o k f₂ D d) (new' : LabelRead w I z o k f₂ T t)
    (join : FixedHead w b S d t) (mw : m ∈ w) (mc : Incident c₂ m)
    (mx : rel D k m x) : rel T k m x := by
  have col := labels.colours
  obtain ⟨y,my'⟩ := raw'.cellAt ka mw
  obtain ⟨p,mp⟩ := total col.first mw
  have eq : x = y := by
    apply raw.sameBaseColumn H zk raw' mx my'
    intro n nw
    obtain ⟨l,_,read⟩ := firstNumber H hw num (typed col.first mp).2 nw
    have key := (read l).mpr rfl
    have out := mask.privateSlot num labels away₀ away₁ mc mp key
    have same : VacantDigit t l ↔ VacantDigit d l := by simp only [VacantDigit,join.tail out]
    exact (old.seen H hw num col.first _ _ _ _ _ mp mx nw key).trans
      ((new'.seen H hw num col.first _ _ _ _ _ mp my' nw key).trans same).symm
  exact eq.symm ▸ my'

def ReserveSource (w i c₂ p D₂ a' : V) : Prop :=
  ∃ v Y, maps v w w ∧ val p v Y ∧
    (∀ n m, n ∈ w → Incident c₂ m → (LinkBit D₂ i n m ↔ LinkBit Y i n m)) ∧
    Passes w a' v

theorem reserveBitsFrom (H : ZF V) (ki : succ k i) (ia : i ∈ a)
    (mid : MiddleRealization w a k c₂ D₀ D₁ Z i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D₂)
    (tail' : RawAfter a Y Z k) (n m : V) (nw : n ∈ w) (mc : Incident c₂ m) :
    LinkBit D₂ i n m ↔ LinkBit Y i n m := by
  rw [mid.reserveBits n m nw mc]
  simp only [LinkBit,rel,tail' i ia (asymm H (succMem ki))]

end IU4102.Native
