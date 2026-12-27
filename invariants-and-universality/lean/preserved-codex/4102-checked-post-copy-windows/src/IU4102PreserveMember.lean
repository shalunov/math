import IU4102ChangePayload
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



def HoldsClass (i p U U' : V) : Prop :=
  ∀ x y, rel U' i x y → ∃ v, rel U i v y ∧ ∀ l, val p x l ↔ val p v l

theorem TreeAction.reassignMember (H : ZF V) (trees : AddressTrees w a L W)
    (old : TreeAction w a L W U) (closed : ParentsClosed w a L W S)
    (nt : rel U i n t) (mw : m ∈ w) (sib : Siblings w a L W i m n)
    (cls : ClassLabels w a L W i p True) (ms : val p m s) (ns : val p n s)
    (fm : ¬ row S i m) (fn : ¬ row S i n) :
    ∃ V', Revision w a L W i S U V' ∧ rel V' i m t ∧ HoldsClass i p U V' := by
  obtain ⟨ia,nw,_⟩ := old.types nt
  obtain ⟨R,act⟩ := exchangeAction H trees ia mw nw sib
  obtain ⟨V',per,read⟩ := act.act.thenAction H old
  have mn : rel R i m n := by
    obtain ⟨b,mb⟩ := act.act.defined ia mw
    have eq : b = n := by
      rcases act.swap m b mb with ⟨_,eq⟩|⟨mn,bm⟩|⟨bad,_⟩
      · exact eq
      · exact bm.trans mn
      exact (bad rfl).elim
    exact eq ▸ mb
  have stable : HoldsClass i p U V' := by
    intro x y xy
    obtain ⟨v,xv,vy⟩ := (read i x y).mp xy
    refine ⟨v,vy,?_⟩
    intro l
    rcases act.swap x v xv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,_,rfl⟩
    · exact ⟨fun ml => unique cls.labels ms ml ▸ ns,fun nl => unique cls.labels ns nl ▸ ms⟩
    · exact ⟨fun nl => unique cls.labels ns nl ▸ ms,fun ml => unique cls.labels ms ml ▸ ns⟩
    exact Iff.rfl
  refine ⟨V',⟨per,?_,?_⟩,(read i m t).mpr ⟨n,mn,nt⟩,stable⟩
  · intro j r d jr rd
    obtain ⟨b,rb⟩ := act.act.defined (old.types rd).1 (old.types rd).2.1
    cases act.fixedMarked H trees closed fm fn jr rb
    exact (read j r d).mpr ⟨r,rb,rd⟩
  intro j ji r d
  constructor
  · intro rd
    obtain ⟨b,rb⟩ := act.act.defined (old.types rd).1 (old.types rd).2.1
    cases act.before j r b ji rb
    exact (read j r d).mpr ⟨r,rb,rd⟩
  intro rd
  obtain ⟨b,rb,bd⟩ := (read j r d).mp rd
  cases act.before j r b ji rb
  exact bd

theorem HoldsClass.members (keep₀ : HoldsClass i p₀ U₀ U₂)
    (keep₁ : HoldsClass i p₁ U₁ U₃) (old : Respects i U₀ U₁ (MemberPair p₀ p₁ q₀ q₁)) :
    Respects i U₂ U₃ (MemberPair p₀ p₁ q₀ q₁) := by
  intro m n r b mn rb
  obtain ⟨x,xn,kx⟩ := keep₀ _ _ mn
  obtain ⟨y,yb,ky⟩ := keep₁ _ _ rb
  rw [← old _ _ _ _ xn yb]
  simp only [MemberPair,kx,ky]

theorem HoldsClass.groups (keep : HoldsClass i p U U') (old : Respects i U U (InGroup p)) :
    Respects i U' U' (InGroup p) := by
  intro m n r b mn rb
  obtain ⟨x,xn,kx⟩ := keep _ _ mn
  obtain ⟨y,yb,ky⟩ := keep _ _ rb
  rw [← old _ _ _ _ xn yb]
  simp only [InGroup,kernel,kx,ky]

end IU4102.Native
