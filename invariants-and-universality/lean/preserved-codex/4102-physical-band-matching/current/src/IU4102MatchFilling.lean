import IU4102MatchRecords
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


/-- The entire recursion takes place over the model's own initial segments. -/
theorem fillTargets (H : ZF V) (hw : omega w) (marks : MarkBank w a L W S)
    (per : TreeAction w a L W U) (i : V) (dw : d ∈ w)
    (P : V → V → Prop) (φ : F) (ρ : Nat → V)
    (read : ∀ h T R, sat φ (push R (push T (push h
      (push w (push a (push L (push W (push S (push U (push i ρ)))))))))) ↔ P T R)
    (start : P S U)
    (next : ∀ T R t, MarkBank w a L W T → TreeAction w a L W R → P T R →
      t ∈ w → ¬ MarkedTarget T R i t →
      ∃ T' R', Grows w a L W T R T' R' ∧ P T' R' ∧ MarkedTarget T' R' i t) :
    ∃ T R, Grows w a L W S U T R ∧ P T R ∧ MarksThrough T R i d := by
  refine stepInduction H hw (fun h => ∃ T R, Grows w a L W S U T R ∧ P T R ∧ MarksThrough T R i h)
    (ex (ex (both (growsF 3 4 5 6 7 8 1 0) (both φ (reachesBoundF 1 0 9 2)))))
    (push w (push a (push L (push W (push S (push U (push i ρ)))))))
    (by intro; simp only [exS,andS,growsS,reachesBoundS,read,push]) ?_ ?_ d dw
  · intro h _ zh
    exact ⟨S,U,⟨marks,per,fun _ _ x => x,fun _ _ _ _ x => x⟩,start,fun x xh => (zh x xh).elim⟩
  rintro t l tw _ tl ⟨T,R,gr,ok,through⟩
  have one : ∃ T' R', Grows w a L W T R T' R' ∧ P T' R' ∧ MarkedTarget T' R' i t := by
    by_cases hit : MarkedTarget T R i t
    · exact ⟨T,R,⟨gr.1,gr.2.1,fun _ _ x => x,fun _ _ _ _ x => x⟩,ok,hit⟩
    exact next T R t gr.1 gr.2.1 ok tw hit
  obtain ⟨T',R',step,fits,hit⟩ := one
  refine ⟨T',R',gr.chain step,fits,?_⟩
  intro x xl
  rcases (tl x).mp xl with xt|rfl
  · exact step.retain (through x xt)
  exact hit

structure Attachment (w a L W S U T U' i m t : V) : Prop where
  old : TreeAction w a L W U
  grows : Grows w a L W S U T U'
  hits : rel U' i m t
  entries : ∀ j n, row T j n ↔ row S j n ∨ (j = i ∧ n = m)

theorem Revision.attachSlot (H : ZF V) (trees : AddressTrees w a L W) (bank : MarkBank w a L W S)
    (per : TreeAction w a L W U) (rev : Revision w a L W k S U U')
    (mt : rel U' i m t) (parents : ∀ j n, PhysicalParent w a L W i m j n → row S j n) :
    ∃ T, Attachment w a L W S U T U' i m t := by
  obtain ⟨T,ok,spec⟩ := bank.attachSlot H trees.nats (rev.per.types mt).2.1 parents
  exact ⟨T,per,⟨ok,rev.per,fun _ _ x => (spec _ _).mpr (.inl x),rev.keep⟩,mt,spec⟩

theorem Attachment.target (h : Attachment w a L W S U T U' i m t) :
    MarkedTarget T U' i t := ⟨m,(h.entries _ _).mpr (.inr ⟨rfl,rfl⟩),h.hits⟩


end IU4102.Native
