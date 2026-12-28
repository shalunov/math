import IU4102LockRigid
import IU4102NativeTraceService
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



theorem DiagramMove.cellUnchangedOfLowerFixed (H : ZF V) (trees : AddressTrees w a L W)
    (move : DiagramMove w a L W U D Y)
    (fixed : ∀ j m n, j ∈ k → rel U j m n → m = n)
    (mt : rel U k m t) (mx : rel D k m x) : rel Y k t x := by
  have ka := (move.per.types mt).1
  obtain ⟨y,ty⟩ := move.target.cellAt ka (move.per.types mt).2.2
  obtain ⟨F',kf,fx⟩ := mx
  have shape := (typed (move.source.roster kf) fx).2
  rcases move.cell mt ⟨F',kf,fx⟩ ty with ⟨_,rfl⟩|⟨j,jk,mask⟩|⟨lk,path⟩
  · exact ty
  · have same : y = x := by
      apply ext H
      intro n
      refine (mask n).trans ⟨?_,?_⟩
      · rintro ⟨b,bx,bn⟩
        exact fixed j b n (succMem jk) bn ▸ bx
      · intro nx
        obtain ⟨b,nb⟩ := move.per.defined (trees.height.1 _ ka _ (succMem jk))
          (shape.2.1 j jk n nx)
        cases fixed j n b (succMem jk) nb
        exact ⟨n,nx,nb⟩
    exact same ▸ ty
  have gx := shape.2.2 lk
  obtain ⟨y',_,unique'⟩ := move.per.cell H trees ka shape
  have identity : MovedCell w L W U k x x := by
    refine .inr (.inr ⟨lk,(move.per.pathExact H trees ka lk gx gx).mpr ?_⟩)
    intro n j b d nb nd
    cases (physicalLocationUnique H trees.nats trees.ladders (trees.wordBank ka) nb nd).2
    obtain ⟨s,v,nj,⟨l,_,nl,_⟩,jv,vb⟩ := nb
    have jk := ladderRankBelow trees.ladders nj
    obtain ⟨m',bm⟩ := move.per.defined (trees.height.1 _ ka _ jk)
      (typed (trees.decode ka nj nl jv).1 vb).2
    exact fixed j b m' jk bm ▸ bm
  have same := (unique' y).mp (.inr (.inr ⟨lk,path⟩))
  exact (same.trans ((unique' x).mp identity).symm) ▸ ty

theorem PhysicalChart.rigidAtRank (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (ka : k ∈ a) (xd : val p x D) (free : FreeColumns w I z o x) :
    RigidBottom D k := by
  intro m n y my' ny
  have raw := (chart.space _).mp (typed chart.fn xd).2
  have dom {t : V} (ty' : rel D k t y) : t ∈ w := by
    obtain ⟨f,kf,fy⟩ := ty'
    exact (typed (raw.roster kf) fy).1
  obtain ⟨l,ml⟩ := bank.slot ka (dom my')
  obtain ⟨r,nr⟩ := bank.slot ka (dom ny)
  have eq := (free.noCollision H hw num (typed chart.fn xd).1 (bank.typeOf ml).2.2
    (bank.typeOf nr).2.2 ((chart.cell bank xd ml).mp my') ((chart.cell bank xd nr).mp ny)).mp rfl
  subst l
  exact (bank.distinct num ml nr).2

/-- A real-typed diagram with genuinely distinct cells in every retained
row has no nontrivial index action on those rows. The first moved row
cannot change its own cells, since every dependency is strictly lower. -/
theorem DiagramMove.fixedThroughoutRigidPrefix (H : ZF V)
    (trees : AddressTrees w a L W) (move : DiagramMove w a L W U D Y)
    (oi : ord i) (below' : RawBelow D Y i) (rigid : ∀ r, r ∈ i → RigidBottom D r) :
    ∀ r m n, r ∈ i → rel U r m n → m = n := by
  intro r m n ri mn
  apply Classical.byContradiction
  intro ne
  obtain ⟨j,ji,⟨l,t,lt,lt'⟩,first⟩ := firstExists H oi
    (fun q => ∃ l t, rel U q l t ∧ l ≠ t)
    (ex (ex (both (relF 3 2 1 0) (.imp (.eq 1 0) .bot)))) (fun _ => U)
    (by intros; simp only [exS,andS,sat,relS,push,Ne,Not])
    ⟨r,ri,m,n,mn,ne⟩
  have low : ∀ q m n, q ∈ j → rel U q m n → m = n := by
    intro q m n qj mn
    apply Classical.byContradiction
    intro neq
    exact first q qj ⟨m,n,mn,neq⟩
  obtain ⟨x,lx⟩ := move.source.cellAt (move.per.types lt).1 (move.per.types lt).2.1
  obtain ⟨f,jf,tx⟩ := move.cellUnchangedOfLowerFixed H trees low lt lx
  exact lt' (rigid j ji l t x lx ⟨f,(below' j ji f).mpr jf,tx⟩)

#print axioms DiagramMove.cellUnchangedOfLowerFixed
#print axioms PhysicalChart.rigidAtRank
#print axioms DiagramMove.fixedThroughoutRigidPrefix
end IU4102.Native
