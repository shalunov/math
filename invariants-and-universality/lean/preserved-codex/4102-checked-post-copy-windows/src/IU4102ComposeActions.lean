import IU4102CopiedPayload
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



/-- Composition of two entire physical slot actions, including address rows. -/
def ActionRow (U T i f : V) : Prop :=
  ∀ m n, val f m n ↔ ∃ b, rel U i m b ∧ rel T i b n

def actionRowF (U T i f : Nat) : F :=
  .all (.all (iffF (valF (f+2) 1 0) (ex (both (relF (U+3) (i+3) 2 0) (relF (T+3) (i+3) 0 1)))))

theorem actionRowS (s : Nat → V) (U T i f : Nat) :
    sat (actionRowF U T i f) s ↔ ActionRow (s U) (s T) (s i) (s f) := by
  simp only [actionRowF,ActionRow,sat,iffS,valS,exS,andS,relS,push]

theorem SlotBank.readAt (bank : SlotBank w a U) (uf : val U i f) :
    rel U i m n ↔ val f m n :=
  ⟨fun ⟨_,ug,mn⟩ => unique bank.family ug uf ▸ mn,fun mn => ⟨f,uf,mn⟩⟩

theorem TreeAction.thenAction (H : ZF V) (left : TreeAction w a L W U)
    (right' : TreeAction w a L W T) :
    ∃ R, TreeAction w a L W R ∧ ∀ i m n, rel R i m n ↔ ∃ b, rel U i m b ∧ rel T i b n := by
  obtain ⟨R,bank,read⟩ := codedGraph (A := el a) (T := SlotPermutation w)
    H ⟨a,fun _ => Iff.rfl⟩ (fun i f => SlotPermutation w f ∧ ActionRow U T i f)
    (both (permutationF 2 0) (actionRowF 3 4 1 0)) (push w (push U fun _ => T))
    (by intros; simp only [andS,permutationS,actionRowS,push]) (by
      intro i ia
      obtain ⟨g,ig⟩ := total left.family ia
      obtain ⟨h,ih⟩ := total right'.family ia
      obtain ⟨f,pf,fr⟩ := SlotPermutation.chainMap H (typed left.family ig).2 (typed right'.family ih).2
      have ar : ActionRow U T i f := by
        intro m n
        simp only [left.readAt ig,right'.readAt ih,fr]
      refine ⟨f,pf,fun u => ⟨?_,fun eq => eq.symm ▸ And.intro pf ar⟩⟩
      rintro ⟨pu,au⟩
      exact graphValUnique H pu.1 pf.1 fun m n => (au m n).trans (ar m n).symm)
  have step (i m n : V) : rel R i m n ↔ ∃ b, rel U i m b ∧ rel T i b n := by
    constructor
    · rintro ⟨f,rf,mn⟩
      exact (((read i f).mp rf).2.2 m n).mp mn
    rintro ⟨b,mb,bn⟩
    obtain ⟨f,rf⟩ := total bank (left.types mb).1
    exact ⟨f,rf,(((read i f).mp rf).2.2 m n).mpr ⟨b,mb,bn⟩⟩
  refine ⟨R,⟨⟨bank⟩,?_⟩,step⟩
  intro i j m n r s mn rs
  obtain ⟨b,mb,bn⟩ := (step i m n).mp mn
  obtain ⟨c,rc,cs⟩ := (step j r s).mp rs
  exact (left.parent _ _ _ _ _ _ mb rc).trans (right'.parent _ _ _ _ _ _ bn cs)

def ParentsClosed (w a L W S : V) : Prop :=
  ∀ i m j n, row S i m → PhysicalParent w a L W i m j n → row S j n

def KeepsAssignments (S U U' : V) : Prop :=
  ∀ i m n, row S i m → rel U i m n → rel U' i m n

def BoundsAt (S i b : V) : Prop := ∀ m, row S i m → m ∈ b

structure ExchangeAction (w a L W i m n U : V) : Prop where
  act : TreeAction w a L W U
  before : ∀ j r t, j ∈ i → rel U j r t → r = t
  swap : ∀ r t, rel U i r t → Exchange m n r t
  beyond : ∀ j r t d, j ∉ i → j ≠ i → rel U j r t → FreeSlot a L W j r d → FreeSlot a L W j t d

end IU4102.Native
