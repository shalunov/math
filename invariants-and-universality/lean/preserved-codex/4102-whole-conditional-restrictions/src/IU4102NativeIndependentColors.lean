import IU4102NativeDiagramPullTests
import IU4102NativeJointMiss
import IU4102AllIncidences
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W X O R B E I z o N θ F₀ t T S p u v J k p₀ p₁ C Q P A G K M F' Y q e : V}

def AllCutColors (w F₀ t J k p₀ p₁ : V) : Prop :=
  ∃ g T, OpenParam w g ∧ RealTests w T ∧
    ∀ r y i f b x x', Passes w T r → val g r y → val F₀ i f →
      val J i b → val p₀ y x → val p₁ y x' → (Observed t f x x' ↔ le b k)

/-- On every true independent physical pair chart, a single open
reparametrization and its internal dense-open list give the complete
ordinal observation vector. Both constant colors are checked
against the original least comeager cuts, without intersecting the
ordinal-length list of observers' test sets. -/
theorem ObserverDisagreement.actualIndependentColors (H : ZF V) (hw : omega w)
    (ad : AD w) (ha : ord a) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (oθ : ord θ) (ls : MapList X R a θ F₀)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D)
    (obs : ObserverDisagreement w a L W X O R B E I z o N θ F₀ t T S p u v J)
    (ka : k ∈ a) :
    ∃ S' g p₀ p₁, (∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j) ∧
      IndependentChart w X p u v S' g p₀ p₁ ∧ AllCutColors w F₀ t J k p₀ p₁ := by
  obtain ⟨S',gg,l,r,mask,ind,cov,win,tests⟩ := obs.split k ka
  let prod := ind.splice.product
  have eq := data.equivalence (u := a) (D := X) (fun _ x => x) (fun _ x => x)
  obtain ⟨c,gc,_,kc,ec⟩ := classGraph H eq.1 eq.2.1 eq.2.2
  have tc : t = c := by
    apply graphValUnique H gt gc
    intro x D
    constructor
    · intro xd
      obtain ⟨D',xd'⟩ := total gc (typed gt xd).1
      have h := ext H (fun y => (rt x D xd y).trans (ec x D' xd' y).symm)
      exact h.symm ▸ xd'
    · intro xd
      obtain ⟨D',xd'⟩ := total gt (typed gc xd).1
      have h := ext H (fun y => (rt x D' xd' y).trans (ec x D xd y).symm)
      exact h ▸ xd'
  have ker : ∀ x y, x ∈ X → y ∈ X → (kernel t x y ↔ meet R a x y) := tc.symm ▸ kc
  have cw := orderedPairWindow H hw ad oθ ls gt ker ind.graphs
    (data.jointOfIndexWindows H hw ha lad tw win)
  obtain ⟨g,D,x₀,x₁,hg,hD,_,_,_,colors⟩ := cw
  refine ⟨S',gg,l,r,mask,ind,g,D,hg,hD,?_⟩
  intro b₀ y i f b x x' bx by' fi ib lx rx
  have cut := (obs.least i f b fi).mp ib
  constructor
  · intro hit
    have hit₀ := (colors _ _ _ _ _ _ bx by' fi lx rx).mp hit
    rcases compareOrd H (leOrd ha cut.1) (leOrd ha (.inl ka)) with hb|hb
    · exact hb
    · obtain ⟨U,hU,miss⟩ := tests i f b fi ib hb
      obtain ⟨P,hP,pull⟩ := doubleTests H hw hU hg hg
      obtain ⟨A,hA,pass⟩ := intersectTests H hw hD hP
      obtain ⟨s,hs,passA⟩ := passRealTests H hw ad hA
      obtain ⟨d,sd⟩ := total hg.fn hs
      have gd := (typed hg.fn sd).2
      obtain ⟨v₀,jv⟩ := total ind.graphs.1 gd
      obtain ⟨v₁,jw⟩ := total ind.graphs.2 gd
      have hh := (colors s d i f v₀ v₁ ((pass s).mp passA).1 sd fi jv jw).mpr hit₀
      exact (miss d gd (pull s d d sd sd ((pass s).mp passA).2).1 ⟨v₀,v₁,jv,jw,hh⟩).elim
  · intro bk
    obtain ⟨U,hU,agree⟩ := cut.2.1
    obtain ⟨Atest,hA,aRead⟩ := chart.pullDiagramTests H hw num bank hU
    obtain ⟨B',hB',bRead⟩ := doubleTests H hw hA prod.openProjection ind.splice.openMap
    obtain ⟨P',hP',pRead⟩ := doubleTests H hw hB' hg hg
    obtain ⟨Q',hQ',qRead⟩ := intersectTests H hw hD hP'
    obtain ⟨s,hs,passQ⟩ := passRealTests H hw ad hQ'
    obtain ⟨d,sd⟩ := total hg.fn hs
    have gd := (typed hg.fn sd).2
    obtain ⟨v₀,jv⟩ := total ind.graphs.1 gd
    obtain ⟨v₁,jw⟩ := total ind.graphs.2 gd
    obtain ⟨x,Qx,xv⟩ := (ind.fst d v₀).mp jv
    obtain ⟨y,Qy,yv⟩ := (ind.snd d v₁).mp jw
    have hs' := (qRead s).mp passQ
    obtain ⟨left,right'⟩ := bRead d x y Qx Qy (pRead s d d sd sd hs'.2).1
    obtain ⟨vX,wX,pre⟩ := (cov v₀ v₁).mp ⟨d,jv,jw⟩
    obtain ⟨vrow,vr⟩ := total data.family vX
    obtain ⟨wrow,wr⟩ := total data.family wX
    have reads : ReadDiagrams w a L W P A G K M C E Q X B v₀ v₁ vrow wrow :=
      ⟨data.toFixedBank,hw,ha,lad,tw,vr,wr⟩
    have same := reads.commonPrefix H data ka pre
    have hit := agree v₀ v₁ vX wX ((aRead x v₀ xv).mp left) ((aRead y v₁ yv).mp right')
      (fun j jb => same j ((subOfLe (leOrd ha (.inl ka)) bk) j jb))
    exact (colors _ _ _ _ _ _ bx by' fi lx rx).mpr ((colors s d i f v₀ v₁ hs'.1 sd fi jv jw).mp hit)

#print axioms ObserverDisagreement.actualIndependentColors
end IU4102.Native
