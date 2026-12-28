import IU4102GluedContinuous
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

theorem BottomLine.near (bank : ColumnBank w a I z o e N) (zz : void z₀)
    (bound : ∀ q i m n, q ∈ d → CellPosition w I z o N q i m n → m ∈ b ∧ n ∈ b)
    (gf : maps f w w) (rb : RealRoster w B) (rt : RealRoster w T)
    (bx : BottomLine z₀ f X B) (ty : BottomLine z₀ f Y T)
    (off : OffSplit z₀ X Y) (rx : RawAddressData w a X)
    (same : SameStrips w b B T) :
    Near w I z o N d X Y := by
  intro q i m n x y qd pos mx my
  by_cases iz : i = z₀
  · subst i
    obtain ⟨_,_,mw,nw⟩ := pos.extent bank
    obtain ⟨l,ml⟩ := total gf mw
    have lx := (bx _ _ _ ml).mpr mx
    have ly := (ty _ _ _ ml).mpr my
    have gx := (typed rb lx).2
    have gy := (typed rt ly).2
    obtain ⟨r,nr⟩ := total gx nw
    have nr' := (same _ _ _ (typed gf ml).2 lx ly _ _ (bound _ _ _ _ qd pos).2).mp nr
    exact ⟨(baseVacancy zz gx nr).trans (baseVacancy zz gy nr').symm,fun li => (li.1 zz).elim⟩
  cases rx.cellUnique mx ((relReplace (off _ iz) m y).mpr my)
  exact ⟨Iff.rfl,fun _ _ => Iff.rfl⟩

theorem BottomLayout.uniqueRoster (H : ZF V)
    (lay : BottomLayout w k c₀ c₁ f g)
    (rb : RealRoster w B) (rt : RealRoster w T)
    (bx : BottomLine z₀ f X B) (by' : BottomLine z₀ g Y B)
    (tx : BottomLine z₀ f X T) (ty : BottomLine z₀ g Y T) : B = T := by
  apply graphValUnique H rb rt
  intro l x
  by_cases lw : l ∈ w
  · rcases lay.covers l lw with ⟨m,ml⟩|⟨n,nl⟩
    · exact (bx _ _ _ ml).trans (tx _ _ _ ml).symm
    exact (by' _ _ _ nl).trans (ty _ _ _ nl).symm
  exact iff_of_false (fun h => lw (typed rb h).1) (fun h => lw (typed rt h).1)

#print axioms BottomLine.near
#print axioms BottomLayout.uniqueRoster
end IU4102.Native
