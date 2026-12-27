import IU4102FusionStrongerTest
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



/-- An actual finite obstruction to servicing an arbitrary open test
from every ancestor-closed finite assignment, even when the precopy
code passes the test. The old mark fixes one bottom slot. -/
def BlockedAt (w a L W I z o N k p₄ p₅ D₀ D₁ T t : V) : Prop :=
  ∃ S₀ S₁ U₀ U₁ Y₀ Y₁ r b, PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₀ U₁ Y₀ Y₁ r b ∧ MarkBank w a L W S₀ ∧
    MarkBank w a L W S₁ ∧ MarkedTarget S₀ U₀ k t ∧
    ∀ n U' s Y, n ∈ w → KeepsAssignments S₀ U₀ U' →
      DiagramMove w a L W U' D₀ Y → val p₄ s Y → ¬ row T n s

theorem blockedWindow (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a)
    (below : RawBelow D₀ D₁ k)
    (zk : void k) (rd : RawAddressData w a D₀) (rt : RawAddressData w a D₁)
    (tw : t ∈ w) (mw : m ∈ w) (mx : rel D₀ k m x)
    (test : ∀ n r, n ∈ w → (row T n r ↔ maps r w w ∧ AvoidsSlot w p₄ k t x r)) :
    BlockedAt w a L W I z o N k p₄ p₅ D₀ D₁ T t := by
  obtain ⟨U,Y₀,Y₁,r,z₀,zz,start⟩ := PairWindow.start H trees num bank chart mask pair' ka below rd rt
  have empty : ∀ i l, ¬ row z₀ i l := fun _ _ ⟨_,⟨v,vz,_⟩,_⟩ => zz v vz
  have ini : MarkBank w a L W z₀ := ⟨start.closed₀,z₀,start.length,fun _ _ h' => (empty _ _ h').elim⟩
  obtain ⟨l,lt⟩ := start.move₀.per.ontoAt ka tw
  have no (b i j : V) (h' : PhysicalParent w a L W k b i j) : False := zk i (trees.parentType h').1
  have sib : Siblings w a L W k m l := fun i j => iff_of_false (no m i j) (no l i j)
  obtain ⟨V',per,mt,keep,pre⟩ := start.move₀.per.reassign H trees ini.1 lt mw sib
    (empty k m) (empty k l)
  obtain ⟨Y₂,Y₃,s,win,_,_⟩ := start.revise H trees num bank chart mask pair' ka below (U₂ := V') ⟨per,keep,pre⟩
    (start.move₁.per.still k z₀)
  obtain ⟨S,marks,_,sm⟩ := ini.add H trees.nats mw (fun i j h' => (no m i j h').elim)
  refine ⟨S,z₀,V',U,Y₂,Y₃,s,z₀,⟨win.code₀,win.code₁,win.move₀,win.move₁,win.prefixEq,
    marks.1,ini.1,win.length,fun j _ _ _ jz => (zz _ jz).elim,win.win₁⟩,marks,ini,⟨m,sm,mt⟩,?_⟩
  intro n U' s' Y nw holds move sy' good
  have tx := move.bottomFixed zk (holds _ _ _ sm mt) mx
  exact ((test _ _ nw).mp good).2.excludes chart pair' sy' tx

theorem PostCopy.blocked (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a)
    (below : RawBelow D₀ D₁ k)
    (zk : void k) (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (first : PostCopy w a L W k i j l p₂ e₂ D₀)
    (prep : PreparedSide w a L W k i j l c₃ p₂ q₂ e₂ Y₀ A D₀)
    (right' : RawAddressData w a D₁) (ry : val p₄ r Y₀) (tw : t ∈ w) :
    ∃ T, RealTests w T ∧ Passes w T r ∧ BlockedAt w a L W I z o N k p₄ p₅ D₀ D₁ T t := by
  obtain ⟨m,x,y,mw,_,_,ty',mx,diff⟩ := first.first.different H trees.nats prep.raw ka tw
  obtain ⟨T,gt,test⟩ := pair'.excludeSlot H trees.nats num bank chart ka tw x
  have ty := (prep.originalSplit H trees ki ij ia _ _).mp ty'
  exact ⟨T,gt,fun n nw => (test n r nw).mpr ⟨(typed pair'.graphs.1 ry).1,Y₀,y,ry,ty,diff⟩,
    blockedWindow H trees num bank chart mask pair' ka below zk prep.raw right' tw mw mx test⟩

end IU4102.Native
