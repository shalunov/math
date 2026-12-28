import IU4102JointTwoLabels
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

def TieDomain (w I z o k h f V₀ V₁ u v P : V) : Prop :=
  ∀ r, r ∈ P ↔ maps r w w ∧
    ∃ x y D T, val u r x ∧ val v r y ∧ val V₀ y D ∧ val V₁ y T ∧
      LabelRead w I z o k h D x ∧ LabelRead w I z o k f T x

theorem tieDomain (H : ZF V) (w I z o k h f V₀ V₁ u v : V) :
    ∃ P, TieDomain w I z o k h f V₀ V₁ u v P := by
  obtain ⟨R,rs⟩ := graphSpace H w w
  obtain ⟨P,read⟩ := sep H R (fun r => ∃ x y D T, val u r x ∧ val v r y ∧ val V₀ y D ∧ val V₁ y T ∧
      LabelRead w I z o k h D x ∧ LabelRead w I z o k f T x)
    (ex (ex (ex (ex (both (valF 5 4 3) (both (valF 6 4 2) (both (valF 7 2 1)
      (both (valF 8 2 0) (both (labelReadF 9 10 11 12 13 14 1 3)
        (labelReadF 9 10 11 12 13 15 0 3))))))))))
    (push u (push v (push V₀ (push V₁ (push w (push I (push z (push o (push k (push h fun _ => f))))))))))
    (by intro; simp only [exS,andS,valS,labelReadS,push])
  exact ⟨P,fun r => (read r).trans (and_congr (rs r) Iff.rfl)⟩

theorem TieDomain.read (prod : StreamProduct w u v)
    (graphs : RawChart w X V₀ V₁) (domain : TieDomain w I z o k h f V₀ V₁ u v P)
    (rp : r ∈ P) (rx : val u r x) (ry : val v r y)
    (yd : val V₀ y D) (yt : val V₁ y T) :
    LabelRead w I z o k h D x ∧ LabelRead w I z o k f T x := by
  obtain ⟨_,_,_,_,_,rx',ry',yd',yt',ok⟩ := (domain r).mp rp
  cases unique prod.fst rx rx'
  cases unique prod.snd ry ry'
  cases unique graphs.1 yd yd'
  cases unique graphs.2 yt yt'
  exact ok

end IU4102.Native
