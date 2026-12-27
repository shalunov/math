import IU4102MatchIncidences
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


def StripFit (k i j b S U D Z : V) : Prop :=
  BaseFit k b S U D Z ∧ LinkFit k i b S U D Z ∧ LinkFit i j b S U D Z

def stripFitF (k i j b S U D Z : Nat) : F :=
  both (baseFitF k b S U D Z) (both (linkFitF k i b S U D Z) (linkFitF i j b S U D Z))

theorem stripFitS (ρ : Nat → V) (k i j b S U D Z : Nat) :
    sat (stripFitF k i j b S U D Z) ρ ↔
    StripFit (ρ k) (ρ i) (ρ j) (ρ b) (ρ S) (ρ U) (ρ D) (ρ Z) := by
  simp only [stripFitF,StripFit,andS,baseFitS,linkFitS]

theorem StripFit.fill (H : ZF V) (hw : omega w) (bw : b ∈ w)
    (marks : MarkBank w a L W S) (per : TreeAction w a L W U)
    (fit : StripFit k i j b S U D Z) (r : V)
    (next : ∀ T R t, MarkBank w a L W T → TreeAction w a L W R → StripFit k i j b T R D Z →
      t ∈ w → ¬ MarkedTarget T R r t →
      ∃ T' R', Grows w a L W T R T' R' ∧ StripFit k i j b T' R' D Z ∧ MarkedTarget T' R' r t) :
    ∃ T R, Grows w a L W S U T R ∧ StripFit k i j b T R D Z ∧ MarksThrough T R r b := by
  exact fillTargets H hw marks per r bw (fun T R => StripFit k i j b T R D Z)
    (stripFitF 10 11 12 13 1 0 14 15) (push k (push i (push j (push b (push D (fun _ => Z))))))
    (by intros; simp only [stripFitS,push]) fit next

theorem StripFit.fromMarks (ki : succ k i) (ij : succ i j)
    (per : TreeAction w a L W U) (raw' : RawAddressData w a Z)
    (payloads : MarkedPayloads S U D k Z) (links : MarkedLinks e S U d D Z)
    (ei : ∃ r, val e i r ∧ r ∈ d) (ej : j ∈ a → ∃ r, val e j r ∧ r ∈ d) (b : V) :
    StripFit k i j b S U D Z := by
  refine ⟨?_,?_,?_⟩
  · intro m x p q n sm mx _ mp xq _
    have eq := raw'.cellUnique (payloads _ _ _ sm mx mp) xq
    subst q
    exact Iff.rfl
  · intro m n x y sm sn mx ny _ _
    obtain ⟨r,ir,rd⟩ := ei
    exact links _ _ _ _ _ _ _ ki ir rd sm sn mx ny
  intro m n x y sm sn mx ny _ _
  obtain ⟨r,jr,rd⟩ := ej (per.types mx).1
  exact links _ _ _ _ _ _ _ ij jr rd sm sn mx ny

theorem zeroStripNe (zk : void k) (ki : succ k i) (ij : succ i j) :
    k ≠ i ∧ k ≠ j ∧ i ≠ j := by
  have ne : k ≠ i := by
    rintro rfl
    exact zk _ (succMem ki)
  refine ⟨ne,?_,?_⟩
  · rintro rfl
    exact zk _ (succMem ij)
  rintro rfl
  exact ((ki i).mp (succMem ij)).elim (zk _) (Ne.symm ne)


end IU4102.Native
