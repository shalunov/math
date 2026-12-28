import IU4102JointBothMoves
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

theorem DigitMotion.carries (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (digits : DigitMotion w I z o π r) (read : ReadCoordinates w r x y)
    (zk : void k) (tw : t ∈ w) (dw : d ∈ w) (td : val π t d)
    (cell : TrialCell w I z o x k d v) : TrialCell w I z o y k t v := by
  have real' : TrialReal w I z o x d v := by
    rcases cell with ⟨_,act⟩|⟨⟨n,nk⟩,_⟩|⟨limit,_⟩
    · exact act
    · exact (zk n (succMem nk)).elim
    exact (limit.1 zk).elim
  refine .inl ⟨zk,real'.1,?_⟩
  intro n b
  rw [real'.2]
  by_cases nw : n ∈ w
  · obtain ⟨i,iw,ei⟩ := firstNumber H hw num tw nw
    obtain ⟨j,_,ej⟩ := firstNumber H hw num dw nw
    have ij := (digits.2 i j).mpr ⟨iw,.inl ⟨t,n,d,(ei _).mpr rfl,td,(ej _).mpr rfl⟩⟩
    have zt : ZeroTrial w I z o x d n ↔ ZeroTrial w I z o y t n := by
      constructor
      · rintro ⟨p,⟨l,dl,lp⟩,zp⟩
        cases (ej l).mp dl
        exact ⟨p,⟨i,(ei i).mpr rfl,(read.2 i _ ij p).mpr lp⟩,zp⟩
      rintro ⟨p,⟨l,tl,lp⟩,zp⟩
      cases (ei l).mp tl
      exact ⟨p,⟨j,(ej j).mpr rfl,(read.2 _ j ij p).mp lp⟩,zp⟩
    simp only [TrialBit,zt]
  simp only [nw,false_and]

theorem LabelRead.moved (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (zk : void k) (ka : k ∈ a) (gh : maps h w w)
    (labels : LabelRead w I z o k h D x)
    (move : DiagramMove w a L W U D Y)
    (digits : DigitMotion w I z o π r) (read : ReadCoordinates w r x y)
    (shift : ∀ n t d, n ∈ b → val h n t → Shifted k U h t d → val π t d) :
    ∀ n t v, n ∈ b → val h n t → rel Y k n v → TrialCell w I z o y k t v := by
  intro n t v nb nt nv
  obtain ⟨m,mn⟩ := move.per.ontoAt ka (typed gh nt).1
  obtain ⟨d,md⟩ := total gh (move.per.types mn).2.1
  obtain ⟨u,mu⟩ := move.source.cellAt ka (move.per.types mn).2.1
  cases move.target.cellUnique (move.bottomFixed zk mn mu) nv
  exact digits.carries H hw num read zk (typed gh nt).2 (typed gh md).2
    (shift _ _ _ nb nt ⟨m,n,mn,nt,md⟩) (labels _ _ _ md mu)


end IU4102.Native
