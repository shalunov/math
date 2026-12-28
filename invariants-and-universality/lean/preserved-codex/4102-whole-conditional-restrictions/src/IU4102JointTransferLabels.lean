import IU4102JointFiniteRealization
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

def Shifted (k U h t b : V) : Prop :=
  ∃ m n, rel U k m n ∧ val h n t ∧ val h m b

def shiftedF (k U h t b : Nat) : F :=
  ex (ex (both (relF (U+2) (k+2) 1 0) (both (valF (h+2) 0 (t+2)) (valF (h+2) 1 (b+2)))))

theorem shiftedS (ρ : Nat → V) (k U h t b : Nat) :
    sat (shiftedF k U h t b) ρ ↔ Shifted (ρ k) (ρ U) (ρ h) (ρ t) (ρ b) := by
  simp only [shiftedF,Shifted,exS,andS,relS,valS,push]

theorem Shifted.rigid (bank : TreeAction w a L W U) (gh : maps h w w) (ih : inj h)
    (l : Shifted k U h t b) (r : Shifted k U h u c) : t = u ↔ b = c := by
  obtain ⟨m,n,mn,nt,mb⟩ := l
  obtain ⟨p,q,pq,qu,pc⟩ := r
  constructor
  · intro eq
    subst u
    cases ih _ _ _ nt qu
    cases bank.distinct mn pq
    exact unique gh mb pc
  intro eq
  subst c
  cases ih _ _ _ mb pc
  cases bank.single mn pq
  exact unique gh nt qu

theorem WingLabels.identify (gh : WingLabels w c₃ c₀ f g h)
    (gf : maps f w w) (fi : inj f) (fg : ApartRows f g) (mt : val h m t) (nb : val f n b) :
    t = b ↔ SharedIndex c₃ c₀ m n := by
  constructor
  · intro e'
    subst t
    rcases gh.read m b mt with ⟨r,mr,rb⟩|⟨_,mg⟩
    · cases fi _ _ _ rb nb
      exact mr
    exact (fg _ _ _ nb mg).elim
  intro mn
  exact unique gf ((gh.common _ _ mn _).mp mt) nb

theorem JointBanks.crossShift (gh : WingLabels w c₃ c₀ f g h) (gf : maps f w w) (fi : inj f) (fg : ApartRows f g)
    (banks : JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U)
    (l : Shifted k U₀ h t b) (r : Shifted k U f u c) : t = u ↔ b = c := by
  obtain ⟨m,n,mn,nt,mb⟩ := l
  obtain ⟨p,q,pq,qu,pc⟩ := r
  exact (gh.identify gf fi fg nt qu).trans
    ((banks.common _ _ _ _ mn pq).symm.trans (gh.identify gf fi fg mb pc).symm)


end IU4102.Native
