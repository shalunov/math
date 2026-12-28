import IU4102JointLiftTests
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

theorem wireBounds (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (gh : maps h w w) (ih : inj h) (k : V) (dw : d ∈ w) :
    ∃ b, b ∈ w ∧ ∀ r s, LabelWire w I z o N k h r s →
      (r ∈ d → s ∈ b) ∧ (s ∈ d → r ∈ b) := by
  refine stepInduction H hw (fun d => ∃ b, b ∈ w ∧
    ∀ r s, LabelWire w I z o N k h r s → (r ∈ d → s ∈ b) ∧ (s ∈ d → r ∈ b))
    (ex (both (.mem 0 2) (.all (.all (.imp (labelWireF 4 5 6 7 8 9 10 1 0)
      (both (.imp (.mem 1 3) (.mem 0 2)) (.imp (.mem 0 3) (.mem 1 2))))))))
    (push w (push I (push z (push o (push N (push k fun _ => h))))))
    (by intro; simp only [exS,andS,sat,labelWireS,push]) ?_ ?_ d dw
  · exact fun d dw zd => ⟨d,dw,fun _ _ _ => ⟨fun h => (zd _ h).elim,fun h => (zd _ h).elim⟩⟩
  rintro x y _ _ xy ⟨b,bw,old⟩
  have one : ∃ c, c ∈ w ∧ ∀ r, LabelWire w I z o N k h x r → r ∈ c := by
    by_cases yes : ∃ r, LabelWire w I z o N k h x r
    · obtain ⟨r,wire⟩ := yes
      have rw : r ∈ w := by obtain ⟨_,_,_,_,_,p⟩ := wire; exact p.1
      obtain ⟨c,cw,rc⟩ := hw.1.2 _ rw
      exact ⟨c,cw,fun s p => (wire.single H hw num bank gh p) ▸ succMem rc⟩
    exact ⟨b,bw,fun r h => (yes ⟨r,h⟩).elim⟩
  have two : ∃ c, c ∈ w ∧ ∀ r, LabelWire w I z o N k h r x → r ∈ c := by
    by_cases yes : ∃ r, LabelWire w I z o N k h r x
    · obtain ⟨r,wire⟩ := yes
      have rw : r ∈ w := by obtain ⟨_,_,_,p,_⟩ := wire; exact (p.extent bank).1
      obtain ⟨c,cw,rc⟩ := hw.1.2 _ rw
      exact ⟨c,cw,fun s p => (wire.inject H hw num bank ih p) ▸ succMem rc⟩
    exact ⟨b,bw,fun r h => (yes ⟨r,h⟩).elim⟩
  obtain ⟨c,cw,fwd⟩ := one
  obtain ⟨e,ew,back⟩ := two
  obtain ⟨l,lw,cl,el'⟩ := jointLength H hw cw ew
  obtain ⟨m,mw,bm,lm⟩ := jointLength H hw bw lw
  refine ⟨m,mw,fun r s wire => ⟨?_,?_⟩⟩
  · intro ry
    rcases (xy _).mp ry with rx|rfl
    · exact bm _ ((old r s wire).1 rx)
    exact lm _ (cl _ (fwd _ wire))
  intro sy
  rcases (xy _).mp sy with sx|rfl
  · exact bm _ ((old r s wire).2 sx)
  exact lm _ (el' _ (back _ wire))

end IU4102.Native
