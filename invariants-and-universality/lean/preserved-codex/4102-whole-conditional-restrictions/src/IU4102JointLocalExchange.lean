import IU4102JointOrbitTests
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

def localPermutationF (w π : Nat) : F :=
  both (permutationF w π) (ex (both (.mem 0 (w+1))
    (.all (.all (.imp (valF (π+3) 1 0) (.imp (.imp (.mem 1 2) .bot) (.eq 1 0)))))))

theorem localPermutationS (ρ : Nat → V) (w π : Nat) :
    sat (localPermutationF w π) ρ ↔ LocalPermutation (ρ w) (ρ π) := by
  simp only [localPermutationF,LocalPermutation,andS,permutationS,sat,exS,valS,Not,push]

theorem LocalPermutation.exchangeInto (H : ZF V) (hw : omega w)
    (local' : LocalPermutation w π) (iw : i ∈ w) (jw : j ∈ w) :
    ∃ ρ, LocalPermutation w ρ ∧ val ρ i j ∧
      ∀ m n, val π m n → m ≠ i → n ≠ j → val ρ m n := by
  obtain ⟨q,iq⟩ := total local'.1.1 iw
  have qw := (typed local'.1.1 iq).2
  obtain ⟨p,gp,change⟩ := exchange H qw jw
  obtain ⟨ρ,gρ,read⟩ := local'.1.chainMap H gp
  obtain ⟨b,bw,stop⟩ := local'.2
  obtain ⟨s,sw,qs⟩ := hw.1.2 _ qw
  obtain ⟨u,uw,ju⟩ := hw.1.2 _ jw
  obtain ⟨t,tw,st,ut⟩ := jointLength H hw sw uw
  obtain ⟨d,dw,bd,td⟩ := jointLength H hw bw tw
  refine ⟨ρ,⟨gρ,d,dw,?_⟩,(read _ _).mpr
    ⟨q,iq,(change _ _).mpr ⟨qw,.inl ⟨rfl,rfl⟩⟩⟩,?_⟩
  · intro m n mn md
    obtain ⟨r,mr,rn⟩ := (read _ _).mp mn
    cases stop _ _ mr (fun mb => md (bd _ mb))
    rcases ((change _ _).mp rn).2 with ⟨rfl,_⟩|⟨rfl,_⟩|⟨_,_,e'⟩
    · exact (md (td _ (st _ (succMem qs)))).elim
    · exact (md (td _ (ut _ (succMem ju)))).elim
    exact e'.symm
  intro m n mn ne nj
  refine (read _ _).mpr ⟨n,mn,(change _ _).mpr
    ⟨(typed local'.1.1 mn).2,.inr (.inr ⟨?_,nj,rfl⟩)⟩⟩
  intro eq
  subst n
  exact ne (local'.1.2.1 _ _ _ mn iq)


end IU4102.Native
