import IU4102JointPrivateMove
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

theorem MarkBank.underCut (H : ZF V) (trees : AddressTrees w a L W) (marks : MarkBank w a L W S)
    (ka : k ∈ a) (ia : i ∈ a) (low : ∀ r n, PhysicalParent w a L W i m r n → r ∈ k) (mw : m ∈ w) :
    ∃ T, MarkBank w a L W T ∧ IncludesMarks S T ∧
      (∀ r n, row T r n → row S r n ∨ r ∈ k) ∧
      ∀ j n, PhysicalParent w a L W i m j n → row T j n := by
  obtain ⟨A,closed,_,im⟩ := marks.closeSlot H trees ia m mw
  obtain ⟨P,pre⟩ := pastExists H A k
  obtain ⟨T,combine⟩ := unionOfTwo H S P
  have read : ∀ j n, row T j n ↔ row S j n ∨ (j ∈ k ∧ row A j n) := by
    intro j n
    constructor
    · rintro ⟨f,⟨q,qt,pair⟩,nf⟩
      rcases (combine q).mp qt with l|r
      · exact .inl ⟨f,⟨q,l,pair⟩,nf⟩
      obtain ⟨ji,jf⟩ := (valPast pre).mp ⟨q,r,pair⟩
      exact .inr ⟨ji,f,jf,nf⟩
    rintro (⟨f,⟨q,qs,pair⟩,nf⟩|⟨ji,f,jf,nf⟩)
    · exact ⟨f,⟨q,(combine q).mpr (.inl qs),pair⟩,nf⟩
    obtain ⟨q,qp,pair⟩ := (valPast pre).mpr ⟨ji,jf⟩
    exact ⟨f,⟨q,(combine q).mpr (.inr qp),pair⟩,nf⟩
  obtain ⟨b,bw,bound⟩ := marks.2
  obtain ⟨c,cw,bound'⟩ := closed.2
  obtain ⟨d,dw,bd,cd⟩ := jointLength H trees.nats bw cw
  refine ⟨T,⟨?_,d,dw,?_⟩,fun _ _ h => (read _ _).mpr (.inl h),?_,?_⟩
  · intro j n l t jn par
    apply (read _ _).mpr
    rcases (read _ _).mp jn with old|⟨ji,prior⟩
    · exact .inl (marks.1 _ _ _ _ old par)
    exact .inr ⟨(ordMember trees.height ka).1 j ji l (trees.parentType par).1,
      closed.1 _ _ _ _ prior par⟩
  · intro j n jn
    rcases (read _ _).mp jn with old|⟨_,prior⟩
    · exact bd _ (bound _ _ old)
    exact cd _ (bound' _ _ prior)
  · exact fun r n rn => ((read r n).mp rn).imp_right And.left
  intro j n par
  exact (read _ _).mpr (.inr ⟨low _ _ par,closed.1 _ _ _ _ im par⟩)

theorem Revision.attachAt (H : ZF V) (trees : AddressTrees w a L W) (marks : MarkBank w a L W S)
    (ka : k ∈ a) (low : ∀ r n, PhysicalParent w a L W i m r n → r ∈ k)
    (rev : Revision w a L W i S U U') (mt : rel U' i m t) :
    ∃ T, Grows w a L W S U T U' ∧ MarkedTarget T U' i t ∧
      ∀ r n, row T r n → row S r n ∨ r ∈ k ∨ (r = i ∧ n = m) := by
  obtain ⟨ia,mw,_⟩ := rev.per.types mt
  obtain ⟨B,b,inc,cov,ps⟩ := marks.underCut H trees ka ia low mw
  obtain ⟨T,bt,read⟩ := b.attachSlot H trees.nats mw ps
  refine ⟨T,⟨bt,rev.per,fun _ _ h => (read _ _).mpr (.inl (inc _ _ h)),rev.keep⟩,
    ⟨m,(read _ _).mpr (.inr ⟨rfl,rfl⟩),mt⟩,?_⟩
  intro r n rn
  exact ((read r n).mp rn).elim (fun h => (cov _ _ h).imp_right Or.inl)
    (fun h => .inr (.inr h))

end IU4102.Native
