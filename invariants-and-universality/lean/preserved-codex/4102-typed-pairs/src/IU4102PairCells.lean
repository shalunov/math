import IU4102PairPrefix
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}

theorem RawAddressData.readCell (raw : RawAddressData w a D) (df : val D k f) :
    rel D k m x ↔ val f m x := by
  refine ⟨?_,fun mx => ⟨f,df,mx⟩⟩
  rintro ⟨g,dg,mx⟩
  exact (unique raw.family dg df) ▸ mx

theorem RawAddressData.cellAt (raw : RawAddressData w a D) (ka : k ∈ a) (mw : m ∈ w) :
    ∃ x, rel D k m x := by
  obtain ⟨f,df⟩ := total raw.family ka
  obtain ⟨x,mx⟩ := total (raw.roster df) mw
  exact ⟨x,f,df,mx⟩

theorem RawAddressData.cellUnique (raw : RawAddressData w a D)
    (mx : rel D k m x) (my : rel D k m y) : x = y := by
  obtain ⟨f,df,mx⟩ := mx
  exact unique (raw.roster df) mx ((raw.readCell df).mp my)

variable (dgm : ReadDiagrams w a L W P A G K M C E Q X B D D' J J')
include dgm

theorem ReadDiagrams.commonCell (H : ZF V) (ka : k ∈ a) (r : RawBelow D D' k)
    (sib : Siblings w a L W k m n) (mx : rel D k m x) (nx : rel D' k n x) :
    SameNode E J J' k m n := by
  obtain ⟨f,df,mx⟩ := mx
  obtain ⟨g,dg,nx⟩ := nx
  by_cases zk : void k
  · exact (dgm.zero H zk df dg mx nx).mpr rfl
  by_cases sk : ∃ j, succ j k
  · obtain ⟨j,jk⟩ := sk
    have subw := (typed (dgm.lraw.successor k j f df jk) mx).2
    exact (dgm.successor H jk df dg mx nx).mpr
      ⟨fun l lx => ⟨l,lx,dgm.diagonal H ka r (succMem jk) (subw l lx)⟩,
        fun l lx => ⟨l,lx,dgm.swap.diagonal H ka r.symm (succMem jk) (subw l lx)⟩,
        dgm.commonParents H ka r jk sib⟩
  have lk : lim k := ⟨zk,sk⟩
  have gx := (typed (dgm.lraw.limit k f df lk) mx).2
  apply (dgm.limit H lk df dg mx nx).mpr
  intro b i l t xl xt
  have xl' := xl
  obtain ⟨_,_,bi,_⟩ := xl'
  have bw := (dgm.bank.spaced.omegaSlots k ka lk b).mp ⟨i,bi⟩
  obtain ⟨u,uw,xu⟩ := dgm.trees.locate H ka gx bi bw
  have el' := (physicalLocationUnique H dgm.nats dgm.ladders (dgm.trees.wordBank ka) xu xl).2
  have et := (physicalLocationUnique H dgm.nats dgm.ladders (dgm.trees.wordBank ka) xu xt).2
  subst l; subst t
  exact dgm.diagonal H ka r (ladderRankBelow dgm.ladders bi) uw

theorem ReadDiagrams.reflectCell (H : ZF V) (ka : k ∈ a) (r : RawBelow D D' k)
    (s : SimplePrefix E J k) (mn : SameNode E J J' k m n)
    (mx : rel D k m x) (ny : rel D' k n y) : x = y := by
  obtain ⟨f,df,mx⟩ := mx
  obtain ⟨g,dg,ny⟩ := ny
  by_cases zk : void k
  · exact (dgm.zero H zk df dg mx ny).mp mn
  by_cases sk : ∃ j, succ j k
  · obtain ⟨j,jk⟩ := sk
    obtain ⟨fw,bw,_⟩ := (dgm.successor H jk df dg mx ny).mp mn
    apply ext H
    intro t
    constructor
    · intro tx
      obtain ⟨l,ly,tl⟩ := fw t tx
      exact (dgm.rigid H ka r s (succMem jk) tl).symm ▸ ly
    · intro ty
      obtain ⟨l,lx,tl⟩ := bw t ty
      exact (dgm.rigid H ka r s (succMem jk) (dgm.swap.symm H tl)) ▸ lx
  have lk : lim k := ⟨zk,sk⟩
  have gx := (typed (dgm.lraw.limit k f df lk) mx).2
  have gy := (typed (dgm.swap.lraw.limit k g dg lk) ny).2
  have paths := (dgm.limit H lk df dg mx ny).mp mn
  apply sameGraph H gx gy
  intro b u v bu bv
  have bw := (typed gx bu).1
  obtain ⟨i,bi⟩ := (dgm.bank.spaced.omegaSlots k ka lk b).mpr bw
  obtain ⟨l,_,xl⟩ := dgm.trees.locate H ka gx bi bw
  obtain ⟨t,_,yt⟩ := dgm.trees.locate H ka gy bi bw
  have eq := dgm.rigid H ka r s (ladderRankBelow dgm.ladders bi) (paths b i l t xl yt)
  subst t
  obtain ⟨h,e,_,⟨d,_,bd,ph⟩,ie,hl⟩ := xl
  obtain ⟨h',e',_,⟨d',_,bd',ph'⟩,ie',hl'⟩ := yt
  have ee := dgm.bank.words.distinct i e' e ie' ie
  subst e'
  have he := (dgm.trees.decode ka bi bd ie).2.2 h' h l hl' hl
  subst h'
  exact unique gx bu (valSub (pastSub ph) ((valPast ph').mpr ⟨succMem bd',bv⟩))


end IU4102.Native
