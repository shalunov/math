import IU4102MatchAncestors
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

/-- Finite private and reciprocal lower columns and all upper columns
in the same initial segment. The demand makes no assertion at incident
lower slots, where the fixed class already dictates the bit. -/
def BandFit (k i j c b S U D Z : V) : Prop :=
  ∀ m t, row S i m → rel U i m t → ∀ n r, r ∈ b →
    (rel U k n r → ¬ Incident c r → (LinkBit D i m n ↔ LinkBit Z i t r)) ∧
    (rel U j n r → (LinkBit D j n m ↔ LinkBit Z j r t))

def bandFitF (k i j c b S U D Z : Nat) : F :=
  .all (.all (.imp (rowF (S+2) (i+2) 1) (.imp (relF (U+2) (i+2) 1 0)
    (.all (.all (.imp (.mem 0 (b+4)) (both
      (.imp (relF (U+4) (k+4) 1 0) (.imp (.imp (incidentF (c+4) 0) .bot)
        (iffF (linkBitF (D+4) (i+4) 3 1) (linkBitF (Z+4) (i+4) 2 0))))
      (.imp (relF (U+4) (j+4) 1 0)
        (iffF (linkBitF (D+4) (j+4) 1 3) (linkBitF (Z+4) (j+4) 0 2))))))))))

theorem bandFitS (ρ : Nat → V) (k i j c b S U D Z : Nat) :
    sat (bandFitF k i j c b S U D Z) ρ ↔
      BandFit (ρ k) (ρ i) (ρ j) (ρ c) (ρ b) (ρ S) (ρ U) (ρ D) (ρ Z) := by
  simp only [BandFit,bandFitF,sat,iffS,andS,linkBitS,rowS,relS,incidentS,Not,push]

theorem Grows.markedThrough (step : Grows w a L W S U T U')
    (marks : MarksThrough S U i d) : MarksThrough T U' i d :=
  fun _ x => step.retain (marks _ x)

theorem Grows.preimage (step : Grows w a L W S U T U')
    (hit : MarkedTarget S U i t) (mt : rel U' i m t) : rel U i m t := by
  obtain ⟨l,sl,lt⟩ := hit
  cases step.2.1.distinct (step.2.2.2 _ _ _ sl lt) mt
  exact lt

theorem Revision.attachClosed (H : ZF V) (trees : AddressTrees w a L W)
    (marks : MarkBank w a L W S) (rev : Revision w a L W i S U U')
    (mt : rel U' i m t) :
    ∃ T, Grows w a L W S U T U' ∧ MarkedTarget T U' i t ∧
      ∀ n, row T i n → row S i n ∨ n = m := by
  obtain ⟨ia,mw,_⟩ := rev.per.types mt
  obtain ⟨A,ok,inc,same,parents⟩ := marks.parentsOnly H trees ia mw
  obtain ⟨T,bt,read⟩ := ok.attachSlot H trees.nats mw parents
  refine ⟨T,⟨bt,rev.per,fun _ _ h => (read _ _).mpr (.inl (inc _ _ h)),rev.keep⟩,
    ⟨m,(read _ _).mpr (.inr ⟨rfl,rfl⟩),mt⟩,?_⟩
  intro n tn
  exact ((read _ _).mp tn).elim (fun h => .inl (same _ h)) (fun h => .inr h.2)

end IU4102.Native
