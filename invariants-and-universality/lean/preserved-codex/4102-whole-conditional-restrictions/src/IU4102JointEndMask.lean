import IU4102JointFibreTransfer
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

def EndMask (w I z o N k h₀ h₁ S : V) : Prop :=
  ∀ j, j ∈ S ↔ j ∈ w ∧ (∃ i, LabelWire w I z o N k h₀ i j ∨ LabelWire w I z o N k h₁ i j)

theorem endMask (H : ZF V) (w I z o N k h₀ h₁ : V) :
    ∃ S, EndMask w I z o N k h₀ h₁ S :=
  sep H w (fun j => ∃ i, LabelWire w I z o N k h₀ i j ∨ LabelWire w I z o N k h₁ i j)
    (ex (alt (labelWireF 2 3 4 5 6 7 8 0 1) (labelWireF 2 3 4 5 6 7 9 0 1)))
    (push w (push I (push z (push o (push N (push k (push h₀ fun _ => h₁)))))))
    (by intro; simp only [exS,orS,labelWireS,push])

theorem EndMask.unchanged (mask : EndMask w I z o N k h₀ h₁ S)
    (left : AlignedDigits w I z o N k h₀ x b)
    (right' : AlignedDigits w I z o N k h₁ y b) (join : FixedHead w b S d t) :
    AlignedDigits w I z o N k h₀ x t ∧ AlignedDigits w I z o N k h₁ y t := by
  constructor
  · intro i j key r
    have jw : j ∈ w := by obtain ⟨_,_,_,_,_,q⟩ := key; exact q.1
    exact (left _ _ key r).trans (join.head _ _ ((mask j).mpr ⟨jw,i,.inl key⟩))
  intro i j key r
  have jw : j ∈ w := by obtain ⟨_,_,_,_,_,q⟩ := key; exact q.1
  exact (right' _ _ key r).trans (join.head _ _ ((mask j).mpr ⟨jw,i,.inr key⟩))

theorem EndMask.privateSlot (num : PairNumbering w I z o) (labels : TripleLabels w c₀ c₁ c₃ c₄ f₂ g₀ g₁ h₀ h₁)
    (mask : EndMask w I z o N k h₀ h₁ S) (away₀ : ApartRows c₀ c₂) (away₁ : ApartRows c₁ c₂)
    (mc : Incident c₂ m) (mb : val f₂ m b) (key : FirstNumber w I z o b n l) : l ∉ S := by
  have col := labels.colours
  intro ls
  obtain ⟨_,i,r⟩ := (mask _).mp ls
  rcases r with r|r
  · obtain ⟨x,n',u,_,xu,k'⟩ := r
    obtain ⟨rfl,_⟩ := num.unique _ _ _ _ _ key.2.1 k'.2.1
    rcases labels.left.read _ _ xu with ⟨v,⟨s,_,sv⟩,vb⟩|⟨_,xb⟩
    · cases col.i₀ _ _ _ mb vb
      exact away₀.excludes ⟨s,sv⟩ mc
    exact col.sep₀₁ _ _ _ mb xb
  obtain ⟨x,n',u,_,xu,k'⟩ := r
  obtain ⟨rfl,_⟩ := num.unique _ _ _ _ _ key.2.1 k'.2.1
  rcases labels.right.read _ _ xu with ⟨v,⟨s,_,sv⟩,vb⟩|⟨_,xb⟩
  · cases col.i₀ _ _ _ mb vb
    exact away₁.excludes ⟨s,sv⟩ mc
  exact col.sep₀₂ _ _ _ mb xb

end IU4102.Native
