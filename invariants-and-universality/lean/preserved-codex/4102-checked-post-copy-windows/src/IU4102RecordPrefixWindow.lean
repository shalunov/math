import IU4102WindowFormula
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



/-- Mark the source preimages of every tested cell, its lower index or
path location as applicable, and all necessary physical ancestors. -/
theorem MarkBank.recordWindow (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (old : MarkBank w a L W S) (move : DiagramMove w a L W U D Y) (bw : b ∈ w) :
    ∃ T, MarkBank w a L W T ∧ IncludesMarks S T ∧ RecordedWindow w L W I z o N T U D b := by
  apply stepInduction H trees.nats (fun b => ∃ T, MarkBank w a L W T ∧ IncludesMarks S T ∧
      RecordedWindow w L W I z o N T U D b)
    (ex (both (markBankF 2 3 4 5 0) (both (includesMarksF 6 0)
      (recordedWindowF 2 4 5 7 8 9 10 0 11 12 1))))
    (push w (push a (push L (push W (push S (push I (push z (push o (push N (push U fun _ => D))))))))))
    (by intro l; simp only [exS,andS,markBankS,includesMarksS,recordedWindowS,push]) _ _ b bw
  · exact fun l _ zl => ⟨S,old,fun _ _ h => h,fun j _ _ _ jl => (zl j jl).elim⟩
  intro l l' _ _ ll old'
  obtain ⟨T,bt,inc,win⟩ := old'
  by_cases pos : ∃ i m n, CellPosition w I z o N l i m n
  · obtain ⟨i,m,n,p⟩ := pos
    obtain ⟨_,ia,mw,nw⟩ := p.extent bank
    obtain ⟨T',bt',it,cell⟩ := bt.recordCell H trees move ia mw nw
    refine ⟨T',bt',inc.chain it,?_⟩
    intro j i' m' n' jl cp
    rcases (ll j).mp jl with prev|eq
    · exact (win _ _ _ _ prev cp).enlarge it
    subst j
    obtain ⟨rfl,rfl,rfl⟩ := p.fixed num bank cp
    exact cell
  refine ⟨T,bt,inc,?_⟩
  intro j i m n jl cp
  rcases (ll j).mp jl with prev|eq
  · exact win _ _ _ _ prev cp
  subst j
  exact (pos ⟨i,m,n,cp⟩).elim

theorem PairWindow.grow (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (old : PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₀ U₁ Y₀ Y₁ r b)
    (mleft : MarkBank w a L W S₀) (mright : MarkBank w a L W S₁) (dw : d ∈ w) :
    ∃ S₂ T, MarkBank w a L W S₂ ∧ MarkBank w a L W T ∧ IncludesMarks S₀ S₂ ∧ IncludesMarks S₁ T ∧
      PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₂ T U₀ U₁ Y₀ Y₁ r d := by
  obtain ⟨S₂,b₂,i₂,w₂⟩ := mleft.recordWindow H trees num bank old.move₀ dw
  obtain ⟨T,bt,it,wt⟩ := mright.recordWindow H trees num bank old.move₁ dw
  exact ⟨S₂,T,b₂,bt,i₂,it,old.code₀,old.code₁,old.move₀,old.move₁,old.prefixEq,b₂.1,bt.1,dw,w₂,wt⟩

end IU4102.Native
