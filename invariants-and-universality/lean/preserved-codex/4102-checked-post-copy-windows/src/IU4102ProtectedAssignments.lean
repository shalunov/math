import IU4102ExchangeAction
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



def MovesMarked (S U j : V) : Prop :=
  ∃ m n, row S j m ∧ rel U j m n ∧ m ≠ n

def movesMarkedF (S U j : Nat) : F :=
  ex (ex (both (rowF (S+2) (j+2) 1) (both (relF (U+2) (j+2) 1 0) (.imp (.eq 1 0) .bot))))

theorem movesMarkedS (s : Nat → V) (S U j : Nat) :
    sat (movesMarkedF S U j) s ↔ MovesMarked (s S) (s U) (s j) := by
  simp only [movesMarkedF,MovesMarked,exS,andS,rowS,relS,sat,Ne,Not,push]

/-- A least moved old node cannot lie beyond the exchange row.
Its marked parent is fixed, and its free digit is unchanged. -/
theorem ExchangeAction.fixedMarked (H : ZF V) (trees : AddressTrees w a L W)
    (act : ExchangeAction w a L W i m n U) (closed : ParentsClosed w a L W S)
    (fm : ¬ row S i m) (fn : ¬ row S i n)
    (marked : row S j r) (rt : rel U j r t) : r = t := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨b,ba,⟨x,y,bx,xy,diff⟩,earlier⟩ :=
    firstExists H trees.height (MovesMarked S U) (movesMarkedF 1 2 0)
      (push S fun _ => U) (by intro; simp only [movesMarkedS,push])
      ⟨j,(act.act.types rt).1,r,t,marked,rt,ne⟩
  by_cases bi : b ∈ i
  · exact diff (act.before b x y bi xy)
  by_cases eq : b = i
  · subst b
    rcases act.swap x y xy with ⟨rfl,_⟩|⟨rfl,_⟩|⟨_,_,yx⟩
    · exact fm bx
    · exact fn bx
    exact diff yx.symm
  have sib : Siblings w a L W b x y := by
    intro l v
    constructor
    · intro xp
      obtain ⟨lb,vw,_⟩ := trees.parentType xp
      obtain ⟨z',vz⟩ := act.act.defined (trees.height.1 b ba l lb) vw
      have same : v = z' := Classical.byContradiction fun h' =>
        earlier l lb ⟨v,z',closed b x l v bx xp,vz,h'⟩
      cases same
      exact (act.act.parent b l x y v v xy vz).mp xp
    intro yp
    obtain ⟨lb,vw,_⟩ := trees.parentType yp
    obtain ⟨u',uv⟩ := act.act.ontoAt (trees.height.1 b ba l lb) vw
    have xp := (act.act.parent b l x y u' v xy uv).mpr yp
    have same : u' = v := Classical.byContradiction fun h' =>
      earlier l lb ⟨u',v,closed b x l u' bx xp,uv,h'⟩
    cases same
    exact xp
  obtain ⟨d,_,xd⟩ := trees.digit (i := b) (act.act.types xy).2.1
  exact diff (trees.fibreUnique H sib xd (act.beyond b x y d bi eq xy xd))

theorem TreeAction.reassign (H : ZF V) (trees : AddressTrees w a L W)
    (old : TreeAction w a L W U) (closed : ParentsClosed w a L W S)
    (nt : rel U i n t) (mw : m ∈ w) (sib : Siblings w a L W i m n)
    (fm : ¬ row S i m) (fn : ¬ row S i n) :
    ∃ V', TreeAction w a L W V' ∧ rel V' i m t ∧ KeepsAssignments S U V' ∧ BankBelow U V' i := by
  obtain ⟨ia,nw,_⟩ := old.types nt
  obtain ⟨R,act⟩ := exchangeAction H trees ia mw nw sib
  obtain ⟨V',per,read⟩ := act.act.thenAction H old
  have mn : rel R i m n := by
    obtain ⟨b,mb⟩ := act.act.defined ia mw
    have eq : b = n := by
      rcases act.swap m b mb with ⟨_,eq⟩|⟨mn,bm⟩|⟨bad,_⟩
      · exact eq
      · exact bm.trans mn
      exact (bad rfl).elim
    exact eq ▸ mb
  refine ⟨V',per,(read i m t).mpr ⟨n,mn,nt⟩,?_,?_⟩
  · intro j r d jr rd
    obtain ⟨b,rb⟩ := act.act.defined (old.types rd).1 (old.types rd).2.1
    cases act.fixedMarked H trees closed fm fn jr rb
    exact (read j r d).mpr ⟨r,rb,rd⟩
  intro j ji r d
  constructor
  · intro rd
    obtain ⟨b,rb⟩ := act.act.defined (old.types rd).1 (old.types rd).2.1
    cases act.before j r b ji rb
    exact (read j r d).mpr ⟨r,rb,rd⟩
  intro rd
  obtain ⟨b,rb,bd⟩ := (read j r d).mp rd
  cases act.before j r b ji rb
  exact bd

end IU4102.Native
