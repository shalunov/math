import IU4102JointPrivateFill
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

theorem AddressTrees.doubleGap (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x) (ki : succ k i) (ij : succ i j) (ja : j ∈ a)
    (p : PhysicalParent w a L W j x r m) : r ∈ k := by
  rcases (ki r).mp (trees.gap H zz tr ij ja p) with rk|rfl
  · exact rk
  obtain ⟨_,_,n,b,l,_,_,_,_,ln,lb⟩ := trees.parentType p
  have lower := tr _ _ _ lb
  obtain ⟨x,⟨y,z,xy,yz,zj⟩,stage⟩ := tripleStepBack H trees.nats zz (tr _ _ _ ln)
  cases succUniq H ij zj
  cases succUniq H ki yz
  obtain ⟨s,sx⟩ := triplePredecessor H trees.nats zz lower xy
  have tx := (stage.resolve_left (fun bad => bad _ (succMem sx))).resolve_left
    (fun bad => bad.2 ⟨_,sx⟩)
  have ka := trees.height.1 _ (trees.height.1 _ ja _ (succMem zj)) _ (succMem yz)
  exact (noSuccessiveRungs H trees.nats trees.height zz ka xy tx lower).elim

theorem MarkBank.topMarks (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x) (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (marks : MarkBank w a L W S) (per : TreeAction w a L W U) (bw : b ∈ w) :
    ∃ T, MarkBank w a L W T ∧ IncludesMarks S T ∧ NoMore i T S ∧ NoMore k T S ∧
      (j ∈ a → MarksThrough T U j b) := by
  by_cases ja : j ∈ a
  · have ka := trees.height.1 _ ia _ (succMem ki)
    have kj := (ordMember trees.height ja).1 i (succMem ij) k (succMem ki)
    have fill := fillTargets H trees.nats marks per j bw
      (fun T R => R = U ∧ NoMore i T S ∧ NoMore k T S)
      (both (.eq 0 8) (both (noMoreF 10 1 7) (noMoreF 11 1 7)))
      (push i fun _ => k)
      (by intros; simp only [andS,noMoreS,sat,push]) ⟨rfl,fun _ h => h,fun _ h => h⟩
    obtain ⟨T,R,gr,⟨rfl,oi,ok⟩,all'⟩ := fill (by
      rintro T R t bank act ⟨rfl,oi,ok⟩ tw _
      obtain ⟨m,mt⟩ := act.ontoAt ja tw
      obtain ⟨T',step,mark,cov⟩ := (act.still j T).attachAt H trees bank ka
        (fun _ _ h => trees.doubleGap H zz tr ki ij ja h) mt
      refine ⟨T',_,step,⟨rfl,?_,?_⟩,mark⟩
      · intro n tn
        rcases cov _ _ tn with h|bad|⟨eq,_⟩
        · exact oi n h
        · exact (asymm H (succMem ki) bad).elim
        subst i
        exact (noSelfMem H j (succMem ij)).elim
      intro n tn
      rcases cov _ _ tn with h|bad|⟨eq,_⟩
      · exact ok n h
      · exact (noSelfMem H _ bad).elim
      subst k
      exact (noSelfMem H _ kj).elim)
    exact ⟨T,gr.1,gr.2.2.1,oi,ok,fun _ => all'⟩
  exact ⟨S,marks,fun _ _ h => h,fun _ h => h,fun _ h => h,fun h => (ja h).elim⟩

end IU4102.Native
