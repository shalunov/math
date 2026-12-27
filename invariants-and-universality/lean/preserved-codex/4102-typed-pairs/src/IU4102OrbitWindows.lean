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

def OnOrbit (w a L W p q g S x y : V) : Prop :=
  ∃ r b u v, Passes w S r ∧ val g r b ∧ val p b u ∧ val q b v ∧
    Reindexed w a L W x u ∧ Reindexed w a L W y v

/-- The whole agreement vector is constant on all pairs which can
individually be taken into one successful chart window. -/
def OrbitWindow (w a L W X F₀ t p q : V) : Prop :=
  ∃ g S u v, OpenParam w g ∧ RealTests w S ∧ u ∈ X ∧ v ∈ X ∧
    OnOrbit w a L W p q g S u v ∧
    ∀ x y, OnOrbit w a L W p q g S x y →
      ∀ i f, val F₀ i f → (Observed t f x y ↔ Observed t f u v)

theorem Reindexed.reverse (H : ZF V) (trees : AddressTrees w a L W)
    (move : Reindexed w a L W x y) : Reindexed w a L W y x := by
  obtain ⟨U,mv⟩ := move
  obtain ⟨S,inv,rev⟩ := mv.per.inverse H
  exact ⟨S,inv,mv.target,mv.source,mv.per.diagramReverse H inv rev trees mv.source mv.target mv.acts⟩

theorem Reindexed.refl (H : ZF V) (trees : AddressTrees w a L W)
    (raw : RawAddressData w a x) : Reindexed w a L W x x := by
  obtain ⟨U,hU,eq⟩ := identityAction H w a L W
  obtain ⟨y,ry,my⟩ := hU.diagram H trees raw
  have move := (my y).mpr rfl
  have e : y = x := by
    apply sameGraph H ry.family raw.family
    intro i g f yg xf
    have ia := (typed raw.family xf).1
    apply sameGraph H (ry.roster yg) (raw.roster xf)
    intro k v u kv ku
    have fixed {r m : V} (ra : r ∈ a) (mw : m ∈ w) : rel U r m m := by
      obtain ⟨n,mn⟩ := hU.defined ra mw
      exact (eq r m n mn).symm ▸ mn
    have gx := (typed (raw.roster xf) ku).2
    obtain ⟨t,_,uniq⟩ := hU.cell H trees ia gx
    have cell := (move.rank raw xf yg).entry hU.toSlotBank (raw.roster xf)
      (fixed ia (typed (raw.roster xf) ku).1) ku kv
    refine ((uniq v).mp cell).trans (Eq.symm ((uniq u).mp ?_))
    by_cases zi : void i
    · exact .inl ⟨zi,rfl⟩
    by_cases si : ∃ j, succ j i
    · obtain ⟨j,ji⟩ := si
      refine .inr (.inl ⟨j,ji,fun l =>
        ⟨fun lu => ⟨l,lu,fixed (trees.height.1 i ia j (succMem ji)) (gx.2.1 j ji l lu)⟩,?_⟩⟩)
      rintro ⟨m,mu,ml⟩
      exact (eq j m l ml) ▸ mu
    have li : lim i := ⟨zi,si⟩
    refine .inr (.inr ⟨li,(hU.pathExact H trees ia li (gx.2.2 li) (gx.2.2 li)).mpr ?_⟩)
    intro n r m l pm pl
    have same := (physicalLocationUnique H trees.nats trees.ladders (trees.wordBank ia) pm pl).2
    subst l
    obtain ⟨s,b,nr,⟨d,_,nd,_⟩,rb,sm⟩ := pm
    exact fixed (trees.height.1 i ia r (ladderRankBelow trees.ladders nr))
      (typed (trees.decode ia nr nd rb).1 sm).2
  subst y
  exact ⟨U,hU,raw,raw,move⟩

theorem FixedDiagram.treeWindows (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q) (ad : AD w) :
    ∃ t, graph t (el X) (cls (el X) (meet R a)) ∧
      (∀ x D, val t x D → rawClass X R a x D) ∧
      ∀ θ F₀, ord θ → MapList X R a θ F₀ →
        ∀ p q', RawChart w X p q' → IndexWindows w a L W p q' →
          OrbitWindow w a L W X F₀ t p q' := by
  obtain ⟨t,gt,rt,win⟩ := data.observerWindows H hw ad
  refine ⟨t,gt,rt,?_⟩
  intro θ F₀ oθ ls p q' ch re
  obtain ⟨g,S,b,d,og,tests,_,_,⟨r,gr,sr⟩,ok⟩ :=
    win θ F₀ oθ ls p q' ch (data.jointOfIndexWindows H hw ha lad tw re)
  obtain ⟨l,rl⟩ := total og.fn gr
  obtain ⟨u,lu⟩ := total ch.1 (typed og.fn rl).2
  obtain ⟨v,lv⟩ := total ch.2 (typed og.fn rl).2
  have ux := (typed ch.1 lu).2
  have vx := (typed ch.2 lv).2
  have trees : AddressTrees w a L W := ⟨hw,ha,lad,data.spaced,data.words⟩
  refine ⟨g,S,u,v,og,tests,ux,vx,⟨r,l,u,v,sr,rl,lu,lv,
    Reindexed.refl H trees ((data.raw u).mp ux),Reindexed.refl H trees ((data.raw v).mp vx)⟩,?_⟩
  rintro x y ⟨r',l',m,n,sr',rl',lm,ln,xm,yn⟩ i f fi
  exact (data.observedReindexed H hw ha lad tw gt rt xm yn).trans
    ((ok r' l' i f m n sr' rl' fi lm ln).trans (ok r l i f u v sr rl fi lu lv).symm)


end IU4102.Native
