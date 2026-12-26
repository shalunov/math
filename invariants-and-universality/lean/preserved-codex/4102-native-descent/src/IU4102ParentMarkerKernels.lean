import IU4102RelativeSelectedNames
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def HistoryParent (P R k i x : V) : Prop :=
  ∃ n g, ParentCoord P k i n ∧ val R i g ∧ val g n x

def ParentKernel (E P R S k l : V) : Prop :=
  ((¬ ∃ i n, ParentCoord P k i n) ∧ (¬ ∃ i n, ParentCoord P l i n)) ∨
    ∃ i x y, HistoryParent P R k i x ∧ HistoryParent P S l i y ∧ rel E i x y

theorem physicalParentRank (H : ZF V) {w a L W i k l r r' m m' : V}
    (lad : ladder w a L) (space : SpacedLadders w a L)
    (p : PhysicalParent w a L W i k r m) (q : PhysicalParent w a L W i l r' m') :
    r = r' := by
  obtain ⟨n,b,_,_,_,_,⟨s,sa,_,_,sb,ns,br⟩,_,_,_,_,_⟩ := p
  obtain ⟨n',b',_,_,_,_,⟨s',sa',_,_,sb',ns',br'⟩,_,_,_,_,_⟩ := q
  obtain ⟨ss,nn⟩ := space.noOverlap s' s n' n i sa' sa ns' ns
  subst s'; subst n'
  have bb := succUniq H sb' sb
  subst b'
  exact ladderRankUnique lad br br'

theorem parentPayload {w a L A C M P R j k y : V}
    (spec : ∀ p z, val M p z ↔ LiftRecord C a p ∧ UniformLift w L A p z)
    (pl : ParentPlan w j P) (good : ∀ r f, val R r f → RankedRoster w C r f)
    (h : ParentCode M P R k j y) :
    ∃ r x, HistoryParent P R k r x ∧ le r j ∧ row C r x ∧ LiftOutput w L A r x j y := by
  obtain ⟨r,n,g,x,p,pn,rg,nx,px,py⟩ := h
  obtain ⟨_,r',j',x',px',out⟩ := (spec p y).mp py
  have ⟨e,e',e''⟩ := tupleInj px' px
  subst r'; subst j'; subst x'
  exact ⟨r,x,⟨n,g,pn,rg,nx⟩,(pl.typed k r n pn).2.1,(typed (good r g rg) nx).2,out⟩

theorem historyParentUnique {w C j P R i k r r' x y : V}
    (pl : ParentPlan w j P) (hR : fam R (el i))
    (good : ∀ r f, val R r f → RankedRoster w C r f)
    (x' : HistoryParent P R k r x) (y' : HistoryParent P R k r' y) : r = r' ∧ x = y := by
  obtain ⟨n,g,pn,rg,nx⟩ := x'
  obtain ⟨n',g',pn',rg',ny⟩ := y'
  obtain ⟨e,e'⟩ := pl.unique k r' n' r n pn' pn
  subst r'; subst n'
  have e := unique hR rg' rg
  subst g'
  exact ⟨rfl,unique (good r g rg) nx ny⟩

/-- The physical root/parent marker distinguishes exactly the printed
root case and the earlier-value parent comparison. A fixed address depth
uses one earlier rank, independent of the diagram and physical child. -/
theorem slotMarkerKernel (H : ZF V) {w a L A C E Q M P R S i j k l g h d m m' : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ja : le j a) (A' : fam A (fun r => le r a))
    (typeA : ∀ r z, val A r z → row C r z)
    (spec : ∀ p z, val M p z ↔ LiftRecord C a p ∧ UniformLift w L A p z)
    (pl : ParentPlan w j P) (hR : fam R (el i)) (hS : fam S (el i))
    (rg : ∀ r f, val R r f → RankedRoster w C r f)
    (sg : ∀ r f, val S r f → RankedRoster w C r f)
    (one : ∀ r s n n', ParentCoord P k r n → ParentCoord P l s n' → r = s)
    (tag : BinaryRankTags C E j g h)
    (mk : SlotMarker M P R g h d k j m) (ml : SlotMarker M P S g h d l j m') :
    rel E j m m' ↔ ParentKernel E P R S k l := by
  have eq := towerEquiv H tw lad ha ja
  rcases mk with ⟨ro,rm⟩|⟨x,xp,xm⟩ <;> rcases ml with ⟨ro',rm'⟩|⟨y,yp,ym⟩
  · exact ⟨fun _ => .inl ⟨ro,ro'⟩,
      fun _ => (parentMarkerEq tag eq.1 eq.2.1 rm rm').mpr trivial⟩
  · obtain ⟨r,y₀,⟨q,_,rp,_,_⟩,_,_,_⟩ := parentPayload spec pl sg yp
    refine ⟨fun e => ((parentMarkerEq tag eq.1 eq.2.1 rm ym).mp e).elim,?_⟩
    rintro (⟨_,no⟩|⟨s,u,v,⟨p,_,pk,_,_⟩,_,_⟩)
    · exact (no ⟨r,q,rp⟩).elim
    · exact (ro ⟨s,p,pk⟩).elim
  · obtain ⟨r,x₀,⟨q,_,rp,_,_⟩,_,_,_⟩ := parentPayload spec pl rg xp
    refine ⟨fun e => ((parentMarkerEq tag eq.1 eq.2.1 xm rm').mp e).elim,?_⟩
    rintro (⟨no,_⟩|⟨s,u,v,_,⟨p,_,pk,_,_⟩,_⟩)
    · exact (no ⟨r,q,rp⟩).elim
    · exact (ro' ⟨s,p,pk⟩).elim
  · obtain ⟨r,x₀,px,rj,rc,rx⟩ := parentPayload spec pl rg xp
    obtain ⟨s,y₀,py,_,sc,sy⟩ := parentPayload spec pl sg yp
    have e : r = s := by
      obtain ⟨n,_,pn,_,_⟩ := px
      obtain ⟨m,_,pm,_,_⟩ := py
      exact one r s n m pn pm
    subst s
    have exactPair := (liftOutputCorrect H hw ha lad tw A' typeA rj ja rc sc rx sy).2.2
    refine ((parentMarkerEq tag eq.1 eq.2.1 xm ym).trans exactPair).trans ⟨?_,?_⟩
    · exact fun e => .inr ⟨r,x₀,y₀,px,py,e⟩
    · rintro (⟨no,_⟩|⟨s,u,v,pu,pv,uv⟩)
      · obtain ⟨q,_,rp,_,_⟩ := px
        exact (no ⟨r,q,rp⟩).elim
      · obtain ⟨es,eu⟩ := historyParentUnique pl hR rg pu px
        obtain ⟨_,ev⟩ := historyParentUnique pl hS sg pv py
        exact es ▸ eu ▸ ev ▸ uv

end IU4102.Native
