import IU4102MatchSeed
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


/-- Internal binary requests, including when the chosen length is nonstandard. -/
theorem matchingCode (H : ZF V) (hw : omega w)
    (P : V → Prop) (φ : F) (ρ : Nat → V)
    (read : ∀ n v z o, sat φ (push v (push n (push z (push o ρ)))) ↔ P n) :
    ∃ h, maps h w w ∧ ∀ n v, val h n v → (P n ↔ void v) := by
  obtain ⟨z,zw,zz⟩ := hw.1.1
  obtain ⟨o,ow,zo⟩ := hw.1.2 _ zw
  obtain ⟨h,gh,ev⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (fun n v => (P n ∧ v = z) ∨ (¬ P n ∧ v = o))
    (alt (both φ (.eq 0 2)) (both (.imp φ .bot) (.eq 0 3)))
    (push z (push o ρ)) (by intros; simp only [orS,andS,sat,read,Not,push]) (by
      intro n _
      by_cases pn : P n
      · exact ⟨z,zw,fun v => by simp [pn]⟩
      exact ⟨o,ow,fun v => by simp [pn]⟩)
  refine ⟨h,gh,?_⟩
  intro n v nv
  rcases ((ev _ _).mp nv).2 with ⟨pn,rfl⟩|⟨pn,rfl⟩
  · exact iff_of_true pn zz
  exact iff_of_false pn (fun vz => vz _ (succMem zo))

theorem matchingDown (H : ZF V) (hw : omega w) (Z i t : V) :
    ∃ h, maps h w w ∧ ∀ n v, val h n v → (LinkBit Z i t n ↔ void v) :=
  matchingCode H hw _ (linkBitF 4 5 6 1) (push Z (push i (fun _ => t)))
    (by intros; simp only [linkBitS,push])

theorem matchingUp (H : ZF V) (hw : omega w) (Z i t : V) :
    ∃ h, maps h w w ∧ ∀ n v, val h n v → (LinkBit Z i n t ↔ void v) :=
  matchingCode H hw _ (linkBitF 4 5 1 6) (push Z (push i (fun _ => t)))
    (by intros; simp only [linkBitS,push])

theorem matchingBase (H : ZF V) (hw : omega w) (k x : V) :
    ∃ h, maps h w w ∧ ∀ n v, val h n v → (ColumnZero k x n ↔ void v) :=
  matchingCode H hw _ (columnZeroF 4 5 1) (push k (fun _ => x))
    (by intros; simp only [columnZeroS,push])


end IU4102.Native
