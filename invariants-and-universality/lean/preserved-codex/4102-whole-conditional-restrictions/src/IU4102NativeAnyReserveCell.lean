import IU4102JointPrivateCells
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

theorem TrialCell.congrDigit (H : ZF V)
    (left : TrialCell w I z o d k p x) (right' : TrialCell w I z o t k p y)
    (digit : ∀ n v, n ∈ w → (TrialDigit w I z o d p n v ↔ TrialDigit w I z o t p n v)) :
    x = y := by
  have zeroEq (n : V) (nw : n ∈ w) :
      ZeroTrial w I z o d p n ↔ ZeroTrial w I z o t p n :=
    exists_congr fun v => and_congr_left' (digit n v nw)
  rcases left with ⟨zk,L⟩ | ⟨⟨j,jk⟩,L⟩ | ⟨lk,L⟩
  · have R : TrialReal w I z o t p y := by
      rcases right' with ⟨_,r⟩ | ⟨⟨j,jk⟩,_⟩ | ⟨lk,_⟩
      · exact r
      · exact (zk j (succMem jk)).elim
      exact (lk.1 zk).elim
    apply graphValUnique H L.1 R.1
    intro n v
    rw [L.2 n v, R.2 n v]
    by_cases nw : n ∈ w
    · simp only [TrialBit, zeroEq n nw]
    · simp [nw]
  · have R := right'.atStep jk
    apply ext H
    intro n
    rw [L n, R n]
    exact and_congr_right (zeroEq n)
  · have R := right'.atLimit lk
    apply graphValUnique H L.1 R.1
    intro n v
    rw [L.2 n v, R.2 n v]
    exact and_congr_right (digit n v)

theorem EndMask.cellAtAnySplit (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (labels : TripleLabels w c₀ c₁ c₃ c₄ f₂ g₀ g₁ h₀ h₁)
    (mask : EndMask w I z o N k h₀ h₁ S) (away₀ : ApartRows c₀ c₂) (away₁ : ApartRows c₁ c₂)
    (ka : k ∈ a) (raw' : RawAddressData w a T)
    (old : LabelRead w I z o k f₂ D d) (new' : LabelRead w I z o k f₂ T t)
    (join : FixedHead w b S d t) (mw : m ∈ w) (mc : Incident c₂ m)
    (mx : rel D k m x) : rel T k m x := by
  obtain ⟨y,my'⟩ := raw'.cellAt ka mw
  obtain ⟨p,mp⟩ := total labels.colours.first mw
  have pw := (typed labels.colours.first mp).2
  have eq : x = y := by
    apply TrialCell.congrDigit H (old m p x mp mx) (new' m p y mp my')
    intro n v nw
    obtain ⟨l,_,read⟩ := firstNumber H hw num pw nw
    have key := (read l).mpr rfl
    have out := mask.privateSlot num labels away₀ away₁ mc mp key
    constructor
    · rintro ⟨r,rkey,rv⟩
      cases (read r).mp rkey
      exact ⟨l,key,(join.tail out v).mpr rv⟩
    · rintro ⟨r,rkey,rv⟩
      cases (read r).mp rkey
      exact ⟨l,key,(join.tail out v).mp rv⟩
  exact eq.symm ▸ my'
#print axioms TrialCell.congrDigit
#print axioms EndMask.cellAtAnySplit
end IU4102.Native
