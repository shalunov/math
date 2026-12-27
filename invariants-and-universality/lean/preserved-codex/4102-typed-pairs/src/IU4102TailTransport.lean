import IU4102ExtendBank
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

theorem PrefixCell.moved (H : ZF V) (trees : AddressTrees w a L W)
    (per : TreeAction w a L W T) (ou : ord u) (ua : sub u a)
    (below : BankBelow U T u) (iu : i ∈ u)
    (gx : CellShape w i x) (gy : CellShape w i y) (cell : PrefixCell w L W U i x y) :
    MovedCell w L W T i x y := by
  by_cases zi : void i
  · exact .inl ⟨zi,(cell.1 zi).symm⟩
  by_cases si : ∃ j, succ j i
  · obtain ⟨j,ji⟩ := si
    refine .inr (.inl ⟨j,ji,fun l => (cell.2.1 j ji l).trans ?_⟩)
    exact exists_congr fun k => and_congr_right fun _ => below j (ou.1 i iu j (succMem ji)) k l
  have li : lim i := ⟨zi,si⟩
  refine .inr (.inr ⟨li,(per.pathExact H trees (ua i iu) li (gx.2.2 li) (gy.2.2 li)).mpr ?_⟩)
  intro n r m b pm qb
  have mb := cell.2.2 li n r m b pm qb
  obtain ⟨_,_,nr,_⟩ := pm
  exact (below r (ou.1 i iu r (ladderRankBelow trees.ladders nr)) m b).mp mb

theorem CoherentPrefix.transport (H : ZF V) (trees : AddressTrees w a L W)
    (ou : ord u) (ua : sub u a) (pre : CoherentPrefix w a L W u U D D')
    (per : TreeAction w a L W T) (below : BankBelow U T u)
    (raw : RawAddressData w a D) (raw' : RawAddressData w a D')
    (act : DiagramMove w a L W T X Y) (same : RawBelow D X u) : RawBelow D' Y u := by
  intro i iu f
  have ia := ua i iu
  obtain ⟨h,dh⟩ := total raw.family ia
  obtain ⟨g,dg⟩ := total raw'.family ia
  obtain ⟨t,yt⟩ := total act.target.family ia
  have eq : g = t := by
    apply sameGraph H (raw'.roster dg) (act.target.roster yt)
    intro n y z ny nz
    obtain ⟨m,mn⟩ := pre.ontoAt iu (typed (raw'.roster dg) ny).1
    obtain ⟨x,mx⟩ := total (raw.roster dh) (pre.types mn).2.1
    have nod := pre.entries i m n h g x y mn dh dg mx ny
    have gx := (typed (raw.roster dh) mx).2
    have gy := (typed (raw'.roster dg) ny).2
    have cy := nod.moved H trees per ou ua below iu gx gy
    have cz := act.cell ((below i iu m n).mp mn) ⟨h,(same i iu h).mp dh,mx⟩ ⟨t,yt,nz⟩
    obtain ⟨b,_,eb⟩ := per.cell H trees ia gx
    exact ((eb y).mp cy).trans ((eb z).mp cz).symm
  subst t
  exact ⟨fun df => (unique raw'.family dg df) ▸ yt,
    fun yf => (unique act.target.family yt yf) ▸ dg⟩

theorem DiagramMove.reflected (H : ZF V) (trees : AddressTrees w a L W) (ua : u ∈ a)
    (f : DiagramMove w a L W T D₀ T₀) (g : DiagramMove w a L W T D₁ T₁)
    (same : RawBelow T₀ T₁ u) : RawBelow D₀ D₁ u := by
  obtain ⟨S,inv,rev⟩ := f.per.inverse H
  have back {x y : V} (a' : DiagramMove w a L W T x y) : DiagramMove w a L W S y x :=
    ⟨inv,a'.target,a'.source,a'.per.diagramReverse H inv rev trees a'.source a'.target a'.acts⟩
  exact (back f).below H trees (back g) ua (fun _ _ _ _ => Iff.rfl) same


end IU4102.Native
