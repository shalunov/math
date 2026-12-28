import IU4102JointReroute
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

def DigitMotion (w I z o π f : V) : Prop :=
  maps f w w ∧ ∀ i j, val f i j ↔ i ∈ w ∧ Reroute w I z o π i j

theorem firstNumber_eq (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (l : FirstNumber w I z o m n i) (r : FirstNumber w I z o m n j) : i = j := by
  obtain ⟨k,_,eq⟩ := firstNumber H hw num (l.unpair num).1 (l.unpair num).2
  exact ((eq _).mp l).trans ((eq _).mp r).symm

theorem digitMotion (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (per : SlotPermutation w π) :
    ∃ f, DigitMotion w I z o π f ∧ inj f := by
  obtain ⟨f,gf,read⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (Reroute w I z o π) (rerouteF 2 3 4 5 6 1 0)
    (push w (push I (push z (push o fun _ => π)))) (by intros; simp only [rerouteS,push])
    (by
      intro i iw
      by_cases ex' : ∃ m n, FirstNumber w I z o m n i
      · obtain ⟨m,n,mn⟩ := ex'
        obtain ⟨b,mb⟩ := total per.1 (mn.unpair num).1
        obtain ⟨j,jw,eq⟩ := firstNumber H hw num (typed per.1 mb).2 (mn.unpair num).2
        refine ⟨j,jw,fun t => ⟨?_,fun e' => .inl ⟨m,n,b,mn,mb,(eq t).mpr e'⟩⟩⟩
        rintro (⟨x,y,d,xy,xd,dy⟩|⟨bad,_⟩)
        · obtain ⟨rfl,rfl⟩ := num.unique _ _ _ _ _ mn.2.1 xy.2.1
          cases unique per.1 mb xd
          exact (eq t).mp dy
        exact (bad ⟨m,n,mn⟩).elim
      refine ⟨i,iw,fun t => ⟨?_,fun e' => .inr ⟨ex',e'.symm⟩⟩⟩
      rintro (⟨m,n,_,mn,_⟩|⟨_,eq⟩)
      · exact (ex' ⟨m,n,mn⟩).elim
      exact eq.symm)
  refine ⟨f,⟨gf,read⟩,?_⟩
  intro i j t it jt
  rcases ((read i t).mp it).2 with ⟨m,n,b,mn,mb,bn⟩|⟨bad,rfl⟩
  · rcases ((read j t).mp jt).2 with ⟨x,y,d,xy,xd,dy⟩|⟨bad,rfl⟩
    · obtain ⟨rfl,rfl⟩ := num.unique _ _ _ _ _ bn.2.1 dy.2.1
      cases per.2.1 _ _ _ mb xd
      exact firstNumber_eq H hw num mn xy
    exact (bad ⟨b,n,bn⟩).elim
  rcases ((read j i).mp jt).2 with ⟨_,n,b,_,_,bn⟩|⟨_,eq⟩
  · exact (bad ⟨b,n,bn⟩).elim
  exact eq.symm


end IU4102.Native
