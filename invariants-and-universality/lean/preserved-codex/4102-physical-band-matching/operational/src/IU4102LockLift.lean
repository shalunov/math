import IU4102LockSwitch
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



theorem TreeAction.anchor (H : ZF V) (trees : AddressTrees w a L W)
    (act : TreeAction w a L W U) (closed : ParentsClosed w a L W S)
    (base : ∀ j x y, j ∈ i → row S j x → rel U j x y → x = y)
    (tail' : ∀ j x y d, j ∉ i → rel U j x y → FreeSlot a L W j x d → FreeSlot a L W j y d)
    (marked : row S j r) (rt : rel U j r t) : r = t := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨b,ba,⟨x,y,bx,xy,diff⟩,earlier⟩ :=
    firstExists H trees.height (MovesMarked S U) (movesMarkedF 1 2 0)
      (push S fun _ => U) (by intro; simp only [movesMarkedS,push])
      ⟨j,(act.types rt).1,r,t,marked,rt,ne⟩
  have bi : b ∉ i := fun h => diff (base _ _ _ h bx xy)
  have par {l v z : V} (parent : PhysicalParent w a L W b x l v)
      (vz : rel U l v z) : v = z :=
    Classical.byContradiction fun ne' => earlier l (trees.parentType parent).1
      ⟨v,z,closed b x l v bx parent,vz,ne'⟩
  have sib : Siblings w a L W b x y := by
    intro l v
    constructor
    · intro h
      obtain ⟨lb,vw,_⟩ := trees.parentType h
      obtain ⟨z,vz⟩ := act.defined (trees.height.1 b ba l lb) vw
      cases par h vz
      exact (act.parent b l x y v v xy vz).mp h
    intro h
    obtain ⟨lb,vw,_⟩ := trees.parentType h
    obtain ⟨u,uv⟩ := act.ontoAt (trees.height.1 b ba l lb) vw
    have p' := (act.parent b l x y u v xy uv).mpr h
    exact par p' uv ▸ p'
  obtain ⟨d,_,xd⟩ := trees.digit (i := b) (act.types xy).2.1
  exact diff (trees.fibreUnique H sib xd (tail' b x y d bi xy xd))

theorem MarkBank.bottomSwitch (H : ZF V) (trees : AddressTrees w a L W)
    (ki : succ k i) (ia : i ∈ a) (zk : void k)
    (sh : SharedLabels w a L W k c priv₀) (bk : MarkBank w a L W S) :
    ∃ U d, TreeAction w a L W U ∧ d ∈ w ∧
      (∀ j x y, row S j x → rel U j x y → x = y) ∧
      ∀ x y, rel U k x y → x ∉ d → ¬ Incident c x → Incident c y := by
  obtain ⟨b,bw,bound⟩ := bk.2
  obtain ⟨σ,d,perm,dw,fix,send⟩ := sh.flip H trees.nats bw
  obtain ⟨T,gt,read⟩ := constantGraph H (A := el i) (B := SlotPermutation w)
    ⟨i,fun _ => Iff.rfl⟩ (c := σ) perm
  have bank : SlotBank w i T := ⟨gt⟩
  have eq {j : V} (ji : j ∈ i) : j = k := ((ki _).mp ji).resolve_left (zk j)
  have law : BankParentLaw w a L W T := by
    intro j l x y m n xy _
    have zj : void j := (eq (bank.types xy).1).symm ▸ zk
    exact iff_of_false (fun h => zj _ (trees.parentType h).1) (fun h => zj _ (trees.parentType h).1)
  obtain ⟨U,act,pre,tail'⟩ := extendSlotBank H trees (ordMember trees.height ia)
    (trees.height.1 i ia) bank law
  have slot {j x y : V} (ji : j ∈ i) (xy : rel U j x y) : val σ x y := by
    obtain ⟨f,jf,fy⟩ := (pre j ji x y).mpr xy
    exact ((read j f).mp jf).2 ▸ fy
  exact ⟨U,d,act,dw,fun _ _ _ h xy =>
    act.anchor H trees bk.1 (fun j x _ ji jx xz => fix _ _ (slot ji xz) (bound j x jx))
      tail' h xy,fun _ _ xy => send _ _ (slot (succMem ki) xy)⟩


end IU4102.Native
