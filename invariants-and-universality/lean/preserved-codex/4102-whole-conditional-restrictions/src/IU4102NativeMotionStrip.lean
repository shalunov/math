import IU4102LockCodes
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

/-- A physical rank strip is copied by the actual stream action, not by
ordinary digitwise copying except at the zero split. -/
theorem LiftGraph.motionStripRead (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (act : TreeAction w a L W U) (send : SendsPrefix U k h)
    (lift' : LiftGraph w I z o N L W U g) (xr : val g x r)
    (lh : val h l m) (jl : CellPosition w I z o N j k l n) :
    ∃ b q q', rel N k m b ∧ TrialStream w I z o x b q ∧
      StreamMotion w L W U k q q' ∧ ∀ v, val r j v ↔ val q' n v := by
  have ex' := jl.extent bank
  obtain ⟨c,lc⟩ := bank.slot ex'.2.1 ex'.2.2.1
  obtain ⟨b,mb⟩ := bank.slot ex'.2.1 (act.types (send _ _ lh)).2.1
  obtain ⟨gx,mv⟩ := (lift'.read _ _).mp xr
  obtain ⟨q,gq,read⟩ := trialStream H trees.nats num gx (bank.typeOf mb).2.2
  obtain ⟨q',_,read'⟩ := act.streamMotion H trees ex'.2.1 gq
  have step := (read' q').mpr rfl
  have tr := (read q).mpr rfl
  have out := mv.readColumn H num bank act trees gx lc ⟨m,b,q,send _ _ lh,mb,tr,step⟩
  exact ⟨b,q,q',mb,tr,step,fun v => (jl.digit H trees.nats num bank lc r v).symm.trans
    ((and_iff_right jl.1).symm.trans (out.2 n v).symm)⟩

variable {q' : V}

theorem LiftGraph.motionStripReadUnique (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (act : TreeAction w a L W U) (send : SendsPrefix U k h)
    (lift' : LiftGraph w I z o N L W U g) (xr : val g x r)
    (lh : val h l m) (jl : CellPosition w I z o N j k l n)
    (mb : rel N k m b) (tr : TrialStream w I z o x b q)
    (step : StreamMotion w L W U k q q') (v : V) :
    val r j v ↔ val q' n v := by
  obtain ⟨c,lc⟩ := bank.slot (jl.extent bank).2.1 (jl.extent bank).2.2.1
  obtain ⟨gx,mv⟩ := (lift'.read _ _).mp xr
  have out := mv.readColumn H num bank act trees gx lc ⟨m,b,q,send _ _ lh,mb,tr,step⟩
  exact (jl.digit H trees.nats num bank lc r v).symm.trans
    ((and_iff_right jl.1).symm.trans (out.2 n v).symm)

#print axioms LiftGraph.motionStripRead
#print axioms LiftGraph.motionStripReadUnique
end IU4102.Native
