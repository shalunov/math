import IU4102ComposeActions
import IU4102TreeObservers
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


def ActionComposite (U T R : V) : Prop :=
  ∀ i m n, rel R i m n ↔ ∃ b, rel U i m b ∧ rel T i b n

theorem ActionComposite.cells (H : ZF V) (trees : AddressTrees w a L W)
    (left : TreeAction w a L W U) (right : TreeAction w a L W T)
    (both : TreeAction w a L W R) (comp : ActionComposite U T R)
    (ia : i ∈ a) (sx : CellShape w i x) (xy : MovedCell w L W U i x y)
    (yz : MovedCell w L W T i y z) : MovedCell w L W R i x z := by
  rcases xy with ⟨zi,rfl⟩|⟨j,ji,row₁⟩|⟨li,path₁⟩
  · rcases yz with ⟨_,rfl⟩|⟨j,ji,_⟩|⟨li,_⟩
    · exact .inl ⟨zi,rfl⟩
    · exact (zi j (succMem ji)).elim
    exact (li.1 zi).elim
  · rcases yz with ⟨zi,_⟩|⟨k,ki,row₂⟩|⟨li,_⟩
    · exact (zi j (succMem ji)).elim
    · cases predEq H ki ji
      refine .inr (.inl ⟨_,ki,?_⟩)
      intro n
      rw [row₂]
      constructor
      · rintro ⟨m,my,mn⟩
        obtain ⟨l,lx,lm⟩ := (row₁ m).mp my
        exact ⟨l,lx,(comp _ _ _).mpr ⟨m,lm,mn⟩⟩
      rintro ⟨l,lx,ln⟩
      obtain ⟨m,lm,mn⟩ := (comp _ _ _).mp ln
      exact ⟨m,(row₁ m).mpr ⟨l,lx,lm⟩,mn⟩
    exact (li.2 ⟨j,ji⟩).elim
  rcases yz with ⟨zi,_⟩|⟨j,ji,_⟩|⟨_,path₂⟩
  · exact (li.1 zi).elim
  · exact (li.2 ⟨j,ji⟩).elim
  refine .inr (.inr ⟨li,(both.pathExact H trees ia li (sx.2.2 li) path₂.1).mpr ?_⟩)
  intro n r k l pk ql
  have step := pk
  obtain ⟨_,_,nr,⟨d,dw,nd,_⟩,_⟩ := step
  have nw := (omegaOrd H trees.nats).1 d dw n (succMem nd)
  obtain ⟨m,_,ym⟩ := trees.locate H ia path₁.1 nr nw
  exact (comp _ _ _).mpr ⟨m,(left.pathExact H trees ia li (sx.2.2 li) path₁.1).mp path₁ _ _ _ _ pk ym,
    (right.pathExact H trees ia li path₁.1 path₂.1).mp path₂ _ _ _ _ ym ql⟩

theorem graphCoincidence (H : ZF V) {A B C : V → Prop} (gf : graph f A B) (gg : graph g A C)
    (both : ∀ m x y, val f m x → val g m y → x = y) : f = g := by
  apply graphValUnique H gf gg
  intro m x
  constructor
  · intro fx
    obtain ⟨y,gy⟩ := total gg (typed gf fx).1
    exact (both _ _ _ fx gy).symm ▸ gy
  intro gx
  obtain ⟨y,fy⟩ := total gf (typed gg gx).1
  exact (both _ _ _ fy gx) ▸ fy

theorem ActionComposite.moves (H : ZF V) (trees : AddressTrees w a L W)
    (both : TreeAction w a L W R) (comp : ActionComposite U T R)
    (one : DiagramMove w a L W U D X) (two : DiagramMove w a L W T X Y) :
    DiagramMove w a L W R D Y := by
  obtain ⟨Z,raw,eq⟩ := both.diagram H trees one.source
  have test : DiagramMove w a L W R D Z := ⟨both,one.source,raw,(eq Z).mpr rfl⟩
  suffices Y = Z by exact this.symm ▸ test
  apply graphCoincidence H two.target.family raw.family
  intro i f g yf zg
  apply graphCoincidence H (two.target.roster yf) (raw.roster zg)
  intro m y z my mz
  have ia := (typed two.target.family yf).1
  obtain ⟨n,nm⟩ := both.ontoAt ia (typed (two.target.roster yf) my).1
  obtain ⟨l,nl,lm⟩ := (comp _ _ _).mp nm
  obtain ⟨x,nx⟩ := one.source.cellAt ia (one.per.types nl).2.1
  obtain ⟨v,lv⟩ := one.target.cellAt ia (one.per.types nl).2.2
  have sx : CellShape w i x := by
    obtain ⟨u,du,ux⟩ := nx
    exact (typed (one.source.roster du) ux).2
  obtain ⟨r,_,er⟩ := both.cell H trees ia sx
  exact ((er y).mp (comp.cells H trees one.per two.per both ia sx (one.cell nl nx lv)
    (two.cell lm lv ⟨f,yf,my⟩))).trans ((er z).mp (test.cell nm nx ⟨g,zg,mz⟩)).symm

theorem Reindexed.chain (H : ZF V) (trees : AddressTrees w a L W)
    (one : Reindexed w a L W D X) (two : Reindexed w a L W X Y) :
    Reindexed w a L W D Y := by
  obtain ⟨U,first⟩ := one
  obtain ⟨T,last⟩ := two
  obtain ⟨R,both,comp⟩ := first.per.thenAction H last.per
  exact ⟨R,ActionComposite.moves H trees both comp first last⟩

#print axioms ActionComposite.cells
#print axioms graphCoincidence
#print axioms ActionComposite.moves
#print axioms Reindexed.chain
end IU4102.Native
