import IU4102MatchObserver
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


/-- The compatibility requirement in addition to ordinary word forcing.
   The successor move writes beyond its own index, so there is no fallback
   digit at that position. -/
theorem MoveIndex.liveMove (H : ZF V) (hw : omega w) (index : MoveIndex w J)
    (iw : i ∈ w) (gh : maps h i w) (gx : maps x w w) (kw : k ∈ w) (ik : i ∈ k)
    (live : TraceAgrees J h x) :
    ∃ m, m ∈ w ∧ ∀ p, appendAt h i m p → TraceAgrees J p x ∧
      ∀ y, maps y w w → TraceAgrees J p y → SameWord x y k := by
  have ow := omegaOrd H hw
  obtain ⟨q,pq⟩ := pastExists H x k
  have gq := pastMaps gx (ow.1 k kw) pq
  obtain ⟨m,qm⟩ := total index.table (show history w q from ⟨k,kw,gq⟩)
  refine ⟨m,(typed index.table qm).2,?_⟩
  intro p ap
  have ph := appendIsPast H gh ap
  constructor
  · rintro n v ⟨j,⟨u,ju,entry⟩,first⟩
    rcases (appendRead H ap).mp ju with old|⟨rfl,rfl⟩
    · apply live _ _ ⟨j,⟨u,old,entry⟩,?_⟩
      rintro l lj ⟨a,b,lb,step⟩
      exact first l lj ⟨a,b,(appendRead H ap).mpr (.inl lb),step⟩
    rcases entry with ⟨q',qm',nv⟩|⟨rfl,no,_⟩
    · cases index.distinct _ _ _ qm' qm
      exact ((valPast pq).mp nv).2
    obtain ⟨v,iv⟩ := total gq ik
    exact (no ⟨v,q,qm,iv⟩).elim
  intro y gy ty n v nk
  have restricted := ty.restrict (ordMember ow iw) ph
  have same : ∃ b, val x n b ∧ val y n b := by
    by_cases prev : ∃ j b, MoveEntry J h j n b
    · obtain ⟨j,b,entry⟩ := prev
      obtain ⟨a,first⟩ := index.firstOfWrite H hw gh (ow.1 _ iw) entry
      exact ⟨a,live n a first,restricted n a first⟩
    obtain ⟨a,na⟩ := total gq nk
    refine ⟨a,((valPast pq).mp na).2,ty n a ⟨i,⟨m,(appendRead H ap).mpr (.inr ⟨rfl,rfl⟩),
      .inl ⟨q,qm,na⟩⟩,?_⟩⟩
    rintro j ji ⟨b,step⟩
    exact prev ⟨j,b,(movePrefix ph).mpr ⟨ji,step⟩⟩
  obtain ⟨b,xb,yb⟩ := same
  exact ⟨fun xv => unique gx xb xv ▸ yb,fun yv => unique gy yb yv ▸ xb⟩


end IU4102.Native
