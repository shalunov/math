import IU4102PrefixRoster
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}

def PrefixCell (w L W U i x y : V) : Prop :=
  (void i → x = y) ∧ (∀ j, succ j i → MovedMask U j x y) ∧
    (lim i → CarriesPath w L W U i x y)

structure CoherentPrefix (w a L W u U D D' : V) : Prop extends SlotBank w u U where
  parent : ∀ i j k l m n, rel U i k l → rel U j m n →
    (PhysicalParent w a L W i k j m ↔ PhysicalParent w a L W i l j n)
  entries : ∀ i k l f g x y, rel U i k l → val D i f → val D' i g →
    val f k x → val g l y → PrefixCell w L W U i x y

variable (dgm : ReadDiagrams w a L W P A G K M C E Q X B D D' J J')
include dgm

theorem ReadDiagrams.parentImage (H : ZF V) (zz : void z) (tr : ∀ l n r, rel L l n r → TripleRank w a z r)
    (su : SimplePrefix E J' u) (ou : ord u)
    (kl : SameNode E J J' i k l) (mn : SameNode E J J' r m n)
    (iu : i ∈ u) (km : PhysicalParent w a L W i k r m) :
    PhysicalParent w a L W i l r n := by
  have edge := km
  obtain ⟨_,_,_,_,_,_,⟨_,_,_,_,pred,ni,nr⟩,_⟩ := edge
  obtain ⟨j,ji⟩ := tripleRankIsSucc H dgm.nats zz (tr _ _ _ ni)
  have ru := ou.1 i iu r (ladderStrict dgm.ladders ni nr (succMem pred))
  obtain ⟨ia,kw,lw⟩ := dgm.extent kl
  obtain ⟨f,df⟩ := total dgm.lraw.family ia
  obtain ⟨g,dg⟩ := total dgm.swap.lraw.family ia
  obtain ⟨S,ks⟩ := total (dgm.lraw.roster df) kw
  obtain ⟨T,lt⟩ := total (dgm.swap.lraw.roster dg) lw
  rcases ((dgm.successor H ji df dg ks lt).mp kl).2.2 with ⟨no,_⟩|⟨s,b,c,kb,lc,bc⟩
  · exact (no ⟨r,m,km⟩).elim
  obtain ⟨rs,mb⟩ := physicalParentUnique H dgm.nats dgm.ladders dgm.bank.spaced dgm.bank.words km kb
  subst s; subst b
  exact (dgm.nodeUnique H su ru bc mn) ▸ lc

theorem ReadDiagrams.compatible (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (zz : void z) (tr : ∀ l n r, rel L l n r → TripleRank w a z r)
    (ou : ord u) (ua : sub u a) (s : SimplePrefix E J u) (t : SimplePrefix E J' u)
    (same : meet R u D D') :
    ∃ U, CoherentPrefix w a L W u U D D' ∧
      ∀ i k l, rel U i k l ↔ i ∈ u ∧ SameNode E J J' i k l := by
  obtain ⟨U,per,read⟩ := dgm.matchSlots H data ua s t same
  refine ⟨U,⟨per,?_,?_⟩,read⟩
  · intro i j k l m n kl mn
    obtain ⟨iu,kl'⟩ := (read i k l).mp kl
    have mn' := ((read j m n).mp mn).2
    exact ⟨dgm.parentImage H zz tr t ou kl' mn' iu,
      dgm.swap.parentImage H zz tr s ou (dgm.symm H kl') (dgm.symm H mn') iu⟩
  · intro i k l f g x y kl df dg kx ly
    obtain ⟨iu,node⟩ := (read i k l).mp kl
    refine ⟨fun zi => (dgm.zero H zi df dg kx ly).mp node,?_,?_⟩
    · intro j ji n
      have ju := ou.1 i iu j (succMem ji)
      obtain ⟨forward,back,_⟩ := (dgm.successor H ji df dg kx ly).mp node
      constructor
      · intro ny
        obtain ⟨m,mx,nm⟩ := back n ny
        exact ⟨m,mx,(read j m n).mpr ⟨ju,dgm.swap.symm H nm⟩⟩
      · rintro ⟨m,mx,mn⟩
        obtain ⟨n',ny',mn'⟩ := forward m mx
        exact (per.single ((read j m n').mpr ⟨ju,mn'⟩) mn) ▸ ny'
    · intro li n r m b pm qb
      have mn := (dgm.limit H li df dg kx ly).mp node n r m b pm qb
      obtain ⟨_,_,nr,_⟩ := pm
      exact (read r m b).mpr ⟨ou.1 i iu r (ladderRankBelow dgm.ladders nr),mn⟩


end IU4102.Native
