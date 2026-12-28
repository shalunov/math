import IU4102JointTransferLabels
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

theorem JointBanks.bothMoves (H : ZF V) (hw : omega w) (gh : WingLabels w c₃ c₀ f g h) (gf : maps f w w) (fi : inj f) (fg : ApartRows f g)
    (banks : JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U) (bw : b ∈ w) :
    ∃ π, LocalPermutation w π ∧
      (∀ n t d, n ∈ b → val h n t → Shifted k U₀ h t d → val π t d) ∧
      (∀ n t d, n ∈ b → val f n t → Shifted k U f t d → val π t d) := by
  obtain ⟨l,lw,bh⟩ := forwardBound H hw gh.labels bw
  obtain ⟨r,rw,bf⟩ := forwardBound H hw gf bw
  obtain ⟨s,sw,ls,rs⟩ := jointLength H hw lw rw
  let P := fun t d => Shifted k U₀ h t d ∨ Shifted k U f t d
  have coherent : ∀ t d u c, P t d → P u c → (t = u ↔ d = c) := by
    rintro t d u c (left|right') (other|rest)
    · exact left.rigid banks.left gh.labels gh.inject other
    · exact banks.crossShift gh gf fi fg left rest
    · have eq := banks.crossShift gh gf fi fg other right'
      exact ⟨fun e' => (eq.mp e'.symm).symm,fun e' => (eq.mpr e'.symm).symm⟩
    exact right'.rigid banks.right gf fi rest
  obtain ⟨π,loc,sat'⟩ := finiteRealization H hw P
    (alt (shiftedF 5 6 7 1 0) (shiftedF 5 8 9 1 0))
    (push k (push U₀ (push h (push U fun _ => f))))
    (by intros; simp only [P,shiftedS,orS,push])
    (by
      rintro _ _ (⟨_,_,_,_,v⟩|⟨_,_,_,_,v⟩)
      · exact (typed gh.labels v).2
      exact (typed gf v).2)
    (fun _ _ _ p q => (coherent _ _ _ _ p q).mp rfl)
    (fun _ _ _ p q => (coherent _ _ _ _ p q).mpr rfl) sw
  exact ⟨π,loc,fun _ _ _ nb nt sh => sat' _ _ (ls _ (bh _ _ nb nt)) (.inl sh),
    fun _ _ _ nb nt sh => sat' _ _ (rs _ (bf _ _ nb nt)) (.inr sh)⟩


end IU4102.Native
