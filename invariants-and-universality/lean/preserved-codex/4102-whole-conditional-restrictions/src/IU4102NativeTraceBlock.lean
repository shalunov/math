import IU4102LockBlock
import IU4102NativeRigidPrefix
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



theorem identityActualDiagram (H : ZF V) (trees : AddressTrees w a L W)
    (per : TreeAction w a L W U) (fix : ∀ j x y, rel U j x y → x = y)
    (raw : RawAddressData w a D) : DiagramMove w a L W U D D := by
  obtain ⟨Y,yr,read⟩ := per.diagram H trees raw
  have move : DiagramMove w a L W U D Y := ⟨per,raw,yr,(read Y).mpr rfl⟩
  have eq : D = Y := by
    apply graphValUnique H raw.family yr.family
    intro j f
    by_cases ja : j ∈ a
    · apply rawByCells H raw yr ja
      intro m x mw mx
      obtain ⟨n,mn⟩ := per.defined ja mw
      cases fix j m n mn
      exact move.cellUnchangedOfLowerFixed H trees (fun q x y _ => fix q x y) mn mx
    exact iff_of_false (fun dv => ja (typed raw.family dv).1) (fun dv => ja (typed yr.family dv).1)
  exact eq.symm ▸ move

theorem ClassBits.blocksAtSplit (H : ZF V) (trees : AddressTrees w a L W)
    (ka : k ∈ a) (ki : succ k i) (oi : ord i)
    (rigid : ∀ j, j ∈ i → RigidBottom D j) (bits : ClassBits D i c p)
    (group : InGroup p m n) (low : RawBelow D Y i) (move : DiagramMove w a L W U D Y)
    (mr : rel U i m r) (ns : rel U i n s) : ¬ TraceSplit w i c Y r s := by
  rintro ⟨l,lw,⟨b,bl⟩,yes,no⟩
  obtain ⟨t,tl⟩ := move.per.ontoAt ka lw
  cases move.fixedThroughoutRigidPrefix H trees oi low rigid k t l (succMem ki) tl
  exact no ((move.link H ki ns tl).mp
    ((bits m n _ group ⟨b,bl,bl⟩).mp ((move.link H ki mr tl).mpr yes)))

theorem TraceTests.obstructionAtSplit (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a)
    (ki : succ k i) (ia : i ∈ a)
    (tests : TraceTests w I z o i c₃ p₄ T₀) (classes : ClassLabels w a L W i p₂ True)
    (rigid : ∀ j, j ∈ i → RigidBottom D₀ j) (bits : ClassBits D₀ i c₃ p₂)
    (locks : Locks u v M r s) (sd : val p₄ s D₀) (st : val p₅ s D₁)
    (low : ∀ t Y, Locks u v M r t → val p₄ t Y → RawBelow D₀ Y i) :
    BlockedTrace w a L W I z o N k i u v M r p₄ p₅ D₀ D₁ T₀ s := by
  have hw := trees.nats
  have raw := (chart.space _).mp (typed pair'.graphs.1 sd).2
  have raw' := (chart.space _).mp (typed pair'.graphs.2 st).2
  obtain ⟨U₀,act,fix⟩ := identityAction H w a L W
  have mv₀ := identityActualDiagram H trees act fix raw
  have mv₁ := identityActualDiagram H trees act fix raw'
  obtain ⟨m,n,mw,nw,ne,group⟩ := classes.repeated H hw
  obtain ⟨x,mx⟩ := mv₀.per.defined ia mw
  obtain ⟨y,ny⟩ := mv₀.per.defined ia nw
  have xy : x ≠ y := fun eq => ne (mv₀.per.distinct (eq ▸ mx) ny)
  obtain ⟨l,lw,code⟩ := num.encode x y (mv₀.per.types mx).2.2 (mv₀.per.types ny).2.2
  obtain ⟨z₀,zw,zz⟩ := hw.1.1
  have empty : ∀ i m, ¬ row z₀ i m := fun _ _ ⟨_,⟨d,dz,_⟩,_⟩ => zz d dz
  have ini : MarkBank w a L W z₀ :=
    ⟨fun _ _ _ _ sm => (empty _ _ sm).elim,z₀,zw,fun _ _ sm => (empty _ _ sm).elim⟩
  obtain ⟨S,bs,_,sm⟩ := ini.closeSlot H trees ia _ mw
  obtain ⟨T,bt,inc,tn⟩ := bs.closeSlot H trees ia _ nw
  refine ⟨locks,?_⟩
  intro b bw
  obtain ⟨S₀,b₀,it,win₀⟩ := bt.recordWindow H trees num bank mv₀ bw
  obtain ⟨S₁,b₁,_,win₁⟩ := ini.recordWindow H trees num bank mv₁ bw
  have im := it _ _ (inc _ _ sm)
  have in' := it _ _ tn
  refine ⟨S₀,S₁,U₀,U₀,m,n,x,y,l,
    ⟨sd,st,mv₀,mv₁,fun _ _ _ _ => Iff.rfl,b₀.1,b₁.1,bw,win₀,win₁⟩,
    b₀,b₁,im,in',mx,ny,xy,lw,code,?_⟩
  intro t U' Y lock keep mv ty' pass
  have split := ((tests.2 _ _ lw).mp pass).2 x y code xy _ ty'
  exact bits.blocksAtSplit H trees ka ki (ordMember trees.height ia) rigid group (low t Y lock ty') mv (keep _ _ _ im mx)
    (keep _ _ _ in' ny) split


#print axioms identityActualDiagram
#print axioms TraceTests.obstructionAtSplit
end IU4102.Native
