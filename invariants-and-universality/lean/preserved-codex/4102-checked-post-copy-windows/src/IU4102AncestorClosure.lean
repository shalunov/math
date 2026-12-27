import IU4102MarkBank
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



def CanMark (w a L W S i : V) : Prop :=
  ∀ m, m ∈ w → ∃ T, MarkBank w a L W T ∧ IncludesMarks S T ∧ row T i m

def canMarkF (w a L W S i : Nat) : F :=
  .all (.imp (.mem 0 (w+1)) (ex (both (markBankF (w+2) (a+2) (L+2) (W+2) 0)
    (both (includesMarksF (S+2) 0) (rowF 0 (i+2) 1)))))

theorem canMarkS (e : Nat → V) (w a L W S i : Nat) :
    sat (canMarkF w a L W S i) e ↔ CanMark (e w) (e a) (e L) (e W) (e S) (e i) := by
  simp only [canMarkF,CanMark,sat,exS,andS,markBankS,includesMarksS,rowS,push]

/-- Close a new entry up the unique physical parent chain by internal
ordinal induction. The bound is a single internal natural over all rows. -/
theorem MarkBank.closeSlot (H : ZF V) (trees : AddressTrees w a L W)
    (old : MarkBank w a L W S) (ia : i ∈ a) : CanMark w a L W S i := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨j,_,fail,earlier⟩ := firstExists H trees.height (fun j => ¬ CanMark w a L W S j)
    (.imp (canMarkF 1 2 3 4 5 0) .bot)
    (push w (push a (push L (push W fun _ => S))))
    (by intro x; simp only [sat,canMarkS,Not,push]) ⟨i,ia,bad⟩
  apply fail
  intro m mw
  by_cases hp : ∃ r n, PhysicalParent w a L W j m r n
  · obtain ⟨r,n,par⟩ := hp
    obtain ⟨rj,nw,_⟩ := trees.parentType par
    have ih : CanMark w a L W S r := Classical.byContradiction (earlier r rj)
    obtain ⟨T,bd,inc,rn⟩ := ih n nw
    have all' : ∀ l b, PhysicalParent w a L W j m l b → row T l b := by
      intro l b other
      obtain ⟨rfl,rfl⟩ := physicalParentUnique H trees.nats trees.ladders trees.spaced trees.words par other
      exact rn
    obtain ⟨R,br,more,jm⟩ := bd.add H trees.nats mw all'
    exact ⟨R,br,inc.chain more,jm⟩
  exact old.add H trees.nats mw (fun l b par => (hp ⟨l,b,par⟩).elim)

theorem MarkBank.closeTarget (H : ZF V) (trees : AddressTrees w a L W)
    (old : MarkBank w a L W S) (per : TreeAction w a L W U) (ia : i ∈ a) (tw : t ∈ w) :
    ∃ T, MarkBank w a L W T ∧ IncludesMarks S T ∧ MarkedTarget T U i t := by
  obtain ⟨m,mt⟩ := per.ontoAt ia tw
  obtain ⟨T,bd,inc,im⟩ := old.closeSlot H trees ia m (per.types mt).2.1
  exact ⟨T,bd,inc,m,im,mt⟩

end IU4102.Native
