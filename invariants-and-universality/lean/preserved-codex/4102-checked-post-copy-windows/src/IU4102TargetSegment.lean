import IU4102MiddleDemand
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



def MarksThrough (S U j d : V) : Prop := ∀ t, t ∈ d → MarkedTarget S U j t

theorem MarkBank.segment (H : ZF V) (trees : AddressTrees w a L W)
    (old : MarkBank w a L W S) (per : TreeAction w a L W U) (j : V) (dw : d ∈ w) :
    ∃ T, MarkBank w a L W T ∧ IncludesMarks S T ∧ (j ∈ a → MarksThrough T U j d) := by
  by_cases ja : j ∈ a
  · suffices ∃ T, MarkBank w a L W T ∧ IncludesMarks S T ∧ MarksThrough T U j d by
      obtain ⟨T,bt,inc,marks⟩ := this
      exact ⟨T,bt,inc,fun _ => marks⟩
    apply stepInduction H trees.nats (fun d => ∃ T, MarkBank w a L W T ∧ IncludesMarks S T ∧
        MarksThrough T U j d)
      (ex (both (markBankF 2 3 4 5 0) (both (includesMarksF 6 0)
        (.all (.imp (.mem 0 2) (ex (both (rowF 2 9 0) (relF 10 9 0 1))))))))
      (push w (push a (push L (push W (push S (push j fun _ => U))))))
      (by intro x; simp only [MarksThrough,MarkedTarget,exS,andS,markBankS,includesMarksS,
        sat,rowS,relS,push]) _ _ d dw
    · exact fun l _ zl => ⟨S,old,fun _ _ h => h,fun t tl => (zl t tl).elim⟩
    intro l l' lw _ ll prev
    obtain ⟨T,bt,inc,mark⟩ := prev
    obtain ⟨R,br,it,fresh⟩ := bt.closeTarget H trees per ja lw
    refine ⟨R,br,inc.chain it,?_⟩
    intro t tl
    rcases (ll t).mp tl with lt|eq
    · obtain ⟨m,sm,mt⟩ := mark _ lt
      exact ⟨m,it _ _ sm,mt⟩
    exact eq.symm ▸ fresh
  exact ⟨S,old,fun _ _ h => h,fun h => (ja h).elim⟩

theorem MarkBank.freeAfter (H : ZF V) (trees : AddressTrees w a L W)
    (old : MarkBank w a L W S) (per : TreeAction w a L W U) (ia : i ∈ a) :
    ∃ b, b ∈ w ∧ ∀ t, t ∉ b → ¬ MarkedTarget S U i t := by
  obtain ⟨c,cw,all'⟩ := old.2
  obtain ⟨f,vf⟩ := total per.family ia
  obtain ⟨b,bw,bd⟩ := forwardBound H trees.nats (typed per.family vf).2.1 cw
  exact ⟨b,bw,fun t tb ⟨m,sm,mt⟩ => tb (bd _ _ (all' i m sm) ((per.readAt vf).mp mt))⟩

theorem MarkedUp.every (up : MarkedUp Y j t S U d g) (marks : MarksThrough S U j d) :
    ReadsUp Y j t d g := fun _ _ nd nx => up _ _ nd nx (marks _ nd)

theorem Revision.restrictMarks (rev : Revision w a L W k T U U') (inc : IncludesMarks S T) :
    Revision w a L W k S U U' :=
  ⟨rev.per,fun i m _ sm mt => rev.keep _ _ _ (inc i m sm) mt,rev.before⟩

end IU4102.Native
