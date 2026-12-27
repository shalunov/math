import IU4102LockAllHeight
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


/-- Add only the requested slot. Ancestors must already be locked. -/
theorem MarkBank.attachSlot (H : ZF V) (hw : omega w) (bank : MarkBank w a L W S)
    (mw : m ∈ w) (parents : ∀ j n, PhysicalParent w a L W i m j n → row S j n) :
    ∃ T, MarkBank w a L W T ∧ ∀ j n, row T j n ↔ row S j n ∨ (j = i ∧ n = m) := by
  obtain ⟨R,safe,inc,hit⟩ := bank.add H hw mw parents
  obtain ⟨b,bw,bd⟩ := safe.2
  obtain ⟨r,sing⟩ := H.2.2.2.1 m m
  obtain ⟨p,pp⟩ := pairExists H i r
  obtain ⟨q,qp⟩ := H.2.2.2.1 p p
  obtain ⟨T,un⟩ := unionOfTwo H S q
  have spec : ∀ j n, row T j n ↔ row S j n ∨ (j = i ∧ n = m) := by
    intro j n
    constructor
    · rintro ⟨c,⟨v,vt,pv⟩,nc⟩
      rcases (un v).mp vt with vs|vq
      · exact .inl ⟨c,⟨v,vs,pv⟩,nc⟩
      have eq := ((qp v).mp vq).elim id id
      subst v
      obtain ⟨rfl,rfl⟩ := pairInj pv pp
      exact .inr ⟨rfl,((sing n).mp nc).elim id id⟩
    rintro (⟨c,⟨v,vs,pv⟩,nc⟩|⟨rfl,rfl⟩)
    · exact ⟨c,⟨v,(un v).mpr (.inl vs),pv⟩,nc⟩
    exact ⟨r,⟨p,(un p).mpr (.inr ((qp p).mpr (.inl rfl))),pp⟩,(sing _).mpr (.inl rfl)⟩
  refine ⟨T,⟨?_,b,bw,?_⟩,spec⟩
  · intro j n k l jn par
    apply (spec _ _).mpr
    apply Or.inl
    rcases (spec j n).mp jn with old|⟨rfl,rfl⟩
    · exact bank.1 j n k l old par
    exact parents k l par
  intro j n jn
  apply bd j
  rcases (spec j n).mp jn with old|⟨rfl,rfl⟩
  · exact inc _ _ old
  exact hit

def Grows (w a L W S U T U' : V) : Prop :=
  MarkBank w a L W T ∧ TreeAction w a L W U' ∧ IncludesMarks S T ∧ KeepsAssignments S U U'

theorem Grows.chain (step : Grows w a L W S U T U') (next : Grows w a L W T U' S' V₀) :
    Grows w a L W S U S' V₀ :=
  ⟨next.1,next.2.1,step.2.2.1.chain next.2.2.1,
    fun i m n sm mn => next.2.2.2 i m n (step.2.2.1 i m sm) (step.2.2.2 i m n sm mn)⟩

theorem Grows.pull (old : TreeAction w a L W U) (step : Grows w a L W S U T U')
    (sm : row S i m) (mx : rel U' i m x) : rel U i m x := by
  obtain ⟨ia,mw,_⟩ := step.2.1.types mx
  obtain ⟨y,my⟩ := old.defined ia mw
  exact (step.2.1.single (step.2.2.2 _ _ _ sm my) mx) ▸ my

theorem Grows.retain (step : Grows w a L W S U T U') (hit : MarkedTarget S U i t) :
    MarkedTarget T U' i t := by
  obtain ⟨m,sm,mt⟩ := hit
  exact ⟨m,step.2.2.1 _ _ sm,step.2.2.2 _ _ _ sm mt⟩


end IU4102.Native
