import IU4102LogicalSymbolMasks
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem physicalPrefixRestriction {w p n m t u : V} (H : ZF V)
    (mn : succ m n) (nt : PhysicalPrefix w p n t) (mu : PhysicalPrefix w p m u) :
    past t n u := by
  obtain ⟨k,_,nk,pt⟩ := nt
  obtain ⟨j,_,mj,pu⟩ := mu
  have e := succEq H mj mn
  subst j
  intro q
  constructor
  · rintro qu
    obtain ⟨qp,s,sn,sq⟩ := (pu q).mp qu
    exact ⟨(pt q).mpr ⟨qp,s,(nk s).mpr (.inl sn),sq⟩,s,sn,sq⟩
  · rintro ⟨qt,s,sn,sq⟩
    exact (pu q).mpr ⟨((pt q).mp qt).1,s,sn,sq⟩

def PhysicalLocation (w L W i p n r k : V) : Prop :=
  ∃ t b, rel L i n r ∧ PhysicalPrefix w p n t ∧ val W r b ∧ val b t k

theorem physicalLocationOfPick {w L W R i p n x : V} (h : PhysicalPick w L W R i p n x) :
    ∃ r k g, PhysicalLocation w L W i p n r k ∧ val R r g ∧ val g k x := by
  obtain ⟨r,t,b,g,k,nr,pt,rb,bk,rg,kx⟩ := h
  exact ⟨r,k,g,⟨t,b,nr,pt,rb,bk⟩,rg,kx⟩

theorem physicalLocationParent (H : ZF V)
    {w a L W i p n m r s k l : V} (ia : i ∈ a) (nw : n ∈ w) (mw : m ∈ w) (mn : succ m n)
    (nk : PhysicalLocation w L W i p n r k) (ml : PhysicalLocation w L W i p m s l) :
    PhysicalParent w a L W r k s l := by
  obtain ⟨t,b,nr,pt,rb,bk⟩ := nk
  obtain ⟨u,e,ms,pu,se,el⟩ := ml
  exact ⟨n,m,t,u,b,e,⟨i,ia,nw,mw,mn,nr,ms⟩,rb,bk,physicalPrefixRestriction H mn pt pu,se,el⟩

theorem physicalRootHasNoParent {w a L W i p n r k : V}
    (space : SpacedLadders w a L) (ia : i ∈ a) (z : void n)
    (nk : PhysicalLocation w L W i p n r k) :
    ¬ ∃ s m, PhysicalParent w a L W r k s m := by
  obtain ⟨_,_,nr,_,_,_⟩ := nk
  rintro ⟨s,m,n',q,_,_,_,_,⟨u,ua,_,_,qn,n'r,_⟩,_,_,_,_,_⟩
  have e := (space.noOverlap u i n' n r ua ia n'r nr).2
  subst n'
  exact z q (succMem qn)

/-- Exactly the parent at the preceding physical path prefix,
on both genuine histories. -/
theorem actualPathParentKernel (H : ZF V)
    {w a L W C E i p q n m r s k k' l l' P R S g h u v j : V}
    (ia : i ∈ a) (nw : n ∈ w) (mw : m ∈ w) (mn : succ m n)
    (nk : PhysicalLocation w L W i p n r k) (nk' : PhysicalLocation w L W i q n r k')
    (ml : PhysicalLocation w L W i p m s l) (ml' : PhysicalLocation w L W i q m s l')
    (phys : ∀ k s m, ParentCoord P k s m ↔ PhysicalParent w a L W r k s m)
    (pl : ParentPlan w j P) (hR : fam R (el r)) (hS : fam S (el r))
    (rchecks : ∀ s g, val R s g → RankedRoster w C s g)
    (schecks : ∀ s g, val S s g → RankedRoster w C s g)
    (rg : val R s g) (sh : val S s h) (lu : val g l u) (lv : val h l' v) :
    ParentKernel E P R S k k' ↔ rel E s u v := by
  have pk := (phys k s l).mpr (physicalLocationParent H ia nw mw mn nk ml)
  have pk' := (phys k' s l').mpr (physicalLocationParent H ia nw mw mn nk' ml')
  have hX : HistoryParent P R k s u := ⟨l,g,pk,rg,lu⟩
  have hY : HistoryParent P S k' s v := ⟨l',h,pk',sh,lv⟩
  refine ⟨?_,fun eq => .inr ⟨s,u,v,hX,hY,eq⟩⟩
  rintro (⟨no,_⟩|⟨s',x,y,hx,hy,xy⟩)
  · exact (no ⟨s,l,pk⟩).elim
  · obtain ⟨e,e'⟩ := historyParentUnique pl hR rchecks hx hX
    have e'' := (historyParentUnique pl hS schecks hy hY).2
    subst s'; subst x; subst y
    exact xy

end IU4102.Native
