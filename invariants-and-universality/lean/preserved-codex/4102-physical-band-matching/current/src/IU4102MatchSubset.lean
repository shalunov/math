import IU4102MatchReciprocal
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



def GroupTape (w N u v Q r : V) : Prop :=
  ∃ t b c U R, val v r t ∧
    val u t b ∧
    val v t c ∧
    ActionPair w N u v U b ∧
    ActionPair w N u v R c ∧
    val Q U R

def groupTapeF (w N u v Q r : Nat) : F :=
  (ex (ex (ex (ex (ex (both (valF (v+5) (r+5) 4)
    (both (valF (u+5) 4 3)
    (both (valF (v+5) 4 2)
    (both (actionPairF (w+5) (N+5) (u+5) (v+5) 1 3)
    (both (actionPairF (w+5) (N+5) (u+5) (v+5) 0 2)
    (valF (Q+5) 1 0)))))))))))

theorem groupTapeS (ρ : Nat → V) (w N u v Q r : Nat) :
    sat (groupTapeF w N u v Q r) ρ ↔ GroupTape (ρ w) (ρ N) (ρ u) (ρ v) (ρ Q) (ρ r) := by
  simp only [groupTapeF,GroupTape,exS,andS,valS,actionPairS,push]

def JointSpaceCode (w N u v k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ a L W P P' : V) : Prop :=
  ∀ r, r ∈ P' ↔ r ∈ P ∧ ∃ t b c U R, val v r t ∧ val u t b ∧ val v t c ∧
    ActionPair w N u v U b ∧ ActionPair w N u v R c ∧ JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U R

theorem jointSpaceCode (H : ZF V) (w N u v k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ a L W P : V) :
    ∃ P', JointSpaceCode w N u v k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ a L W P P' := by
  obtain ⟨Q,_,read⟩ := jointSpace H w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀
  obtain ⟨P',spec⟩ := sep H P (GroupTape w N u v Q)
    (groupTapeF 1 2 3 4 5 0) (push w (push N (push u (push v fun _ => Q))))
    (by intro; simp only [groupTapeS,push])
  refine ⟨P',?_⟩
  intro r
  rw [spec]
  exact and_congr Iff.rfl (by simp only [GroupTape,read])

theorem ActionPair.sameGraph (H : ZF V) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (prod : StreamProduct w u v)
    (act₀ : TreeAction w a L W U) (act₁ : TreeAction w a L W R)
    (p : ActionPair w N u v U b) (q : ActionPair w N u v R b) : U = R := by
  apply graphValUnique H act₀.family act₁.family
  intro i f
  have eq : ∀ f g, val U i f → val R i g → f = g := by
    intro f g uf rg
    apply graphValUnique H (typed act₀.family uf).2.1 (typed act₁.family rg).2.1
    intro m n
    rw [← act₀.readAt uf,← act₁.readAt rg]
    constructor
    · intro mn
      exact (p.sameSlot num bank prod q (act₀.types mn).1 (act₀.types mn).2.1).mp mn
    intro mn
    exact (p.sameSlot num bank prod q (act₁.types mn).1 (act₁.types mn).2.1).mpr mn
  constructor
  · intro uf
    obtain ⟨g,rg⟩ := total act₁.family (typed act₀.family uf).1
    exact (eq _ _ uf rg).symm ▸ rg
  intro rf
  obtain ⟨g,ug⟩ := total act₀.family (typed act₁.family rf).1
  exact eq _ _ ug rf ▸ ug


end IU4102.Native
