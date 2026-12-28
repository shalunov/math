import IU4102NativeFuseFixed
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

theorem FixesBelow.agree (ka : sub k a)
    (act₀ : TreeAction w a L W U₀) (act₁ : TreeAction w a L W U₁)
    (fix₀ : FixesBelow U₀ k) (fix₁ : FixesBelow U₁ k) : BankBelow U₀ U₁ k := by
  intro j jk m n
  constructor
  · intro mn
    obtain ⟨l,ml⟩ := act₁.defined (ka _ jk) (act₀.types mn).2.1
    exact ((fix₁ _ _ _ jk ml).symm.trans (fix₀ _ _ _ jk mn)) ▸ ml
  intro mn
  obtain ⟨l,ml⟩ := act₀.defined (ka _ jk) (act₁.types mn).2.1
  exact ((fix₀ _ _ _ jk ml).symm.trans (fix₁ _ _ _ jk mn)) ▸ ml

theorem DiagramMove.rawBelowOfFixed (H : ZF V) (trees : AddressTrees w a L W)
    (ka : k ∈ a) (mv : DiagramMove w a L W U D Y) (fix : FixesBelow U k) : RawBelow D Y k := by
  obtain ⟨R,act,nop⟩ := identityAction H w a L W
  have id' := identityActualDiagram H trees act nop mv.source
  exact id'.below H trees mv ka (FixesBelow.agree (trees.height.1 _ ka) act mv.per
    (fun _ _ _ _ => nop _ _ _) fix) (fun _ _ _ => Iff.rfl)

theorem ThroughRows.pullBackWithFixed (H : ZF V) (trees : AddressTrees w a L W)
    (ka : k ∈ a) (move : DiagramMove w a L W U D Y) (fix : FixesBelow U k)
    (raw : RawAddressData w a Z) (same : ThroughRows k i j Y Z) :
    ∃ D', RawAddressData w a D' ∧ ThroughRows k i j D D' ∧ RawBelow Z D' k ∧ Reindexed w a L W D' Z := by
  obtain ⟨U',inv,rev⟩ := move.per.inverse H
  have act := move.per.diagramReverse H inv rev trees move.source move.target move.acts
  have back : DiagramMove w a L W U' Y D := ⟨inv,move.target,move.source,act⟩
  obtain ⟨D',new,code⟩ := inv.diagram H trees raw
  have out := (code D').mpr rfl
  have back' : DiagramMove w a L W U' Z D' := ⟨inv,raw,new,out⟩
  refine ⟨D',new,?_,back'.rawBelowOfFixed H trees ka ?_,
    Reindexed.reverse H trees ⟨U',inv,raw,new,out⟩⟩
  · exact fun r low f => (back.rankTransfer (same _ low) (fun _ => Iff.rfl) f).trans (out.2 r f).symm
  intro j m n jk mn
  exact (fix j n m jk ((rev j m n).mp mn)).symm

/-- Tail completion may replace the common prefix, but it does so on
one actual spliced common prefix. Pulling back the fixed-prefix motions
retains precisely that new shared prefix, and exactly the old three
active rows of each source. -/
theorem TailTest.transportToCommonPrefix (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ l, l ∈ S' ↔ l ∈ w ∧ HeadMask w I z o N k l)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a)
    (ki : succ k i) (ij : succ i j)
    (tail' : OutsideRows w I z o N k i j S) (sect : TailTest w u v S h g₀ D A)
    (gr : maps r w w) (pass : Passes w A r) (rl : val p₄ r l) (rm : val p₅ r m)
    (fl : DiagramMove w a L W U₀ D₀ l) (fm : DiagramMove w a L W U₁ D₁ m)
    (fix₀ : FixesBelow U₀ k) (fix₁ : FixesBelow U₁ k) :
    ∃ Y₀ Y₁ s x' l',
      RawAddressData w a Y₀ ∧ RawAddressData w a Y₁ ∧ RawBelow Y₀ Y₁ k ∧
      ThroughRows k i j D₀ Y₀ ∧ ThroughRows k i j D₁ Y₁ ∧
      MeetsByIndex w a L W p₄ p₅ D Y₀ Y₁ ∧
      val u s x' ∧ val p x' l' ∧ Passes w D s ∧ RawBelow l' Y₀ k := by
  let prod := pair'.splice.product
  have sub' := trees.height.1 _ ka
  have hw := trees.nats
  obtain ⟨s,⟨x,y,x',y',rx,ry,sx,sy,hx,hy⟩,ok⟩ := sect.complete H hw prod gr pass
  obtain ⟨_,rx',xl⟩ := (pair'.fst _ _).mp rl
  cases unique prod.fst rx rx'
  obtain ⟨R,yr⟩ := total chart.fn (typed prod.snd ry).2
  obtain ⟨R',yr'⟩ := total chart.fn hy.1
  obtain ⟨L',xl'⟩ := total chart.fn hx.1
  obtain ⟨z,sz⟩ := total pair'.splice.openMap.fn (typed prod.fst sx).1
  obtain ⟨M',zm'⟩ := total chart.fn (typed pair'.splice.openMap.fn sz).2
  have sm' := (pair'.snd _ _).mpr ⟨z,sz,zm'⟩
  have in₀ := pair'.actualRightSuffix H hw num bank chart mask sub' rx ry xl yr rm
  have in₁ := pair'.actualRightSuffix H hw num bank chart mask sub' sx sy xl' yr' sm'
  have base₁ := tail'.same H hw num bank chart yr yr' hy
  have kept₁ : ThroughRows k i j m M' := by
    intro r low f
    by_cases ra : r ∈ a
    · have no : r ∉ k := by
        rcases low with rfl|rfl|rfl
        · exact noSelfMem H r
        · exact fun ik => noSelfMem H k ((ordMember trees.height ka).1 r ik k (succMem ki))
        have ni : i ∉ k := fun ik => noSelfMem H k ((ordMember trees.height ka).1 i ik k (succMem ki))
        exact fun jk => ni ((ordMember trees.height ka).1 r jk i (succMem ij))
      exact (in₀.2 r ra no f).symm.trans ((base₁ r low f).trans (in₁.2 r ra no f))
    exact iff_of_false (fun h => ra (typed fm.target.family h).1)
      (fun h => ra (typed ((chart.space _).mp (typed chart.fn zm').2).family h).1)
  obtain ⟨Y₀,yl,eq₀,prefix₀,ml⟩ := (tail'.same H hw num bank chart xl xl' hx).pullBackWithFixed
    H trees ka fl fix₀ ((chart.space _).mp (typed chart.fn xl').2)
  obtain ⟨Y₁,yr₁,eq₁,prefix₁,mr⟩ := kept₁.pullBackWithFixed
    H trees ka fm fix₁ ((chart.space _).mp (typed chart.fn zm').2)
  exact ⟨Y₀,Y₁,s,x',L',yl,yr₁,fun j jk f => (prefix₀ j jk f).symm.trans
    ((in₁.1 j jk f).trans (prefix₁ j jk f)),eq₀,eq₁,
    ⟨s,L',M',(typed prod.fst sx).1,ok,(pair'.fst _ _).mpr ⟨_,sx,xl'⟩,sm',ml,mr⟩,
    sx,xl',ok,prefix₀⟩

#print axioms TailTest.transportToCommonPrefix
end IU4102.Native
