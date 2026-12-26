import Constancy621
open IU16410
namespace IU621
universe u
variable {M : Sets.{u}} {f a b r c q S : M.obj}

theorem ZF.invInjection (h : ZF M) (mf : M.Map f a b)
    (fi : M.InjOn f a) (onto : M.Onto f a b) : M.AtMost b a := by
  have dr : D2 M (fun y x => M.atPair f x y) :=
    fun C _ _ hy hx => Ctx.edge h (C.const _) hx hy
  obtain ⟨g,mg,ev⟩ := h.graph b a dr (by
    intro y hy
    obtain ⟨x,hx,ex⟩ := onto _ hy
    exact ⟨x,hx,(h.edge_iff mf _ _).mpr ⟨hx,ex⟩,
      fun _ hz p => fi _ _ hz hx ((h.map_eval mf p).2.trans ex.symm)⟩)
  refine ⟨g,mg,?_⟩
  intro y z hy hz e
  exact (h.map_eval mf (ev _ hy)).2.symm.trans
    ((congrArg (M.app f) e).trans (h.map_eval mf (ev _ hz)).2)

theorem ZF.both (h : ZF M) (ab : M.AtMost a b) (ba : M.AtMost b a) : M.Equinum a b := by
  obtain ⟨_,mf,fi⟩ := ab
  obtain ⟨_,mg,gi⟩ := ba
  obtain ⟨u,mu,ui,uo,_⟩ := h.bernstein mf fi mg gi
  exact ⟨u,mu,ui,uo⟩

theorem hcBridge (M : Sets.{u}) (a : M.obj) : IU611.HC M a ↔ HC M a := by
  constructor
  · rintro ⟨t,⟨m,u,p⟩,c⟩
    exact ⟨t,⟨u,m,fun _ h e => p _ e h⟩,c⟩
  · rintro ⟨t,⟨u,m,p⟩,c⟩
    exact ⟨t,⟨m,u,fun _ e h => p _ h e⟩,c⟩

theorem ZF.orderBridge (h : ZF M) : IU611.WellOrder M r a ↔ WO M r a := by
  constructor
  · rintro ⟨p,i,t,c,l⟩
    refine ⟨p,i,t,c,?_⟩
    rintro s sub ⟨x,hx⟩
    exact l s sub (fun e => h.empty x (e ▸ hx))
  · intro u
    refine ⟨u.pairs,u.irrefl,u.trans,u.compare,?_⟩
    intro s sub ne
    apply u.least s sub
    apply Classical.byContradiction
    intro no
    exact ne (h.ext _ _ (fun x => iff_of_false (fun e => no ⟨x,e⟩) (h.empty _)))

theorem ZF.mapOfGraph (h : ZF M) (g : IU611.GraphOn M f S) :
    M.Map f S (M.sUnion (M.sUnion f)) := by
  refine ⟨g.1,?_⟩
  intro x hx
  have p := g.2 x hx
  refine ⟨(h.union _ _).mpr ⟨M.pair x (M.app f x),?_,(h.pair _ _ _).mpr (.inr rfl)⟩,p⟩
  exact (h.union _ _).mpr ⟨_,p,(h.pair _ _ _).mpr (.inr rfl)⟩

theorem ZF.simultaneousBridge (h : ZF M) : IU611.Simultaneous M S ↔ TCOrders M S := by
  constructor
  · rintro ⟨f,g,ev⟩
    refine ⟨f,_,h.mapOfGraph g,?_⟩
    intro a ha
    obtain ⟨t,⟨m,u,p⟩,w⟩ := ev _ ha
    exact ⟨t,⟨u,m,fun _ h e => p _ e h⟩,h.orderBridge.mp w⟩
  · rintro ⟨f,b,mf,ev⟩
    refine ⟨f,⟨mf.1,fun _ e => (mf.2 _ e).2⟩,?_⟩
    intro a ha
    obtain ⟨t,⟨u,m,p⟩,w⟩ := ev _ ha
    exact ⟨t,⟨m,u,fun _ e h => p _ h e⟩,h.orderBridge.mpr w⟩

section
variable [iu : IU611.ZF M]

theorem nextOmega (M : Sets.{u}) [iu : IU611.ZF M] : M.Next M.omega M.omegaOne := by
  have h := from611 M
  have o := IU611.omegaOneOrdinal M
  have uncountable : ¬ M.AtMost M.omegaOne M.omega :=
    fun e => h.irrefl _ ((iu.omegaOne_spec _).mpr ⟨o,e⟩)
  refine ⟨⟨o,?_⟩,(iu.omegaOne_spec _).mpr ⟨h.omegaOrd,
    IU611.subsetInj (IU611.subRefl _)⟩,?_⟩
  · rintro b hb ⟨f,mf,fi,fo⟩
    exact uncountable (h.trans (h.invInjection mf fi fo) ((iu.omegaOne_spec _).mp hb).2)
  · intro b cb wb
    rcases IU611.ordinalCompare o cb.1 with e|e|e
    · exact .inl e
    · exact .inr e
    · exact (cb.2 M.omega wb (h.both (IU611.subsetInj (cb.1.1 _ wb))
        ((iu.omegaOne_spec _).mp e).2)).elim

theorem equinumQuotient (C : IU611.Cantor M c) (R : IU611.Quotient M c r)
    (Q : QuotientZero M q) : M.Equinum r q := by
  have h := from611 M
  obtain ⟨g,mg,_,og,_,ker⟩ := h.binaryBridge C
  obtain ⟨p,mp,op,_,eq⟩ := h.projZero Q
  obtain ⟨u,mu,e⟩ := h.comp mg mp
  obtain ⟨t,mt,_,_,eq'⟩ := IU611.projection C R
  have onto : M.Onto u c q := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := op _ ha
    obtain ⟨y,hy,rfl⟩ := og _ hx
    exact ⟨y,hy,e _ hy⟩
  apply h.both (quotientBridge C R Q)
  apply IU611.descend mu onto mt
  intro x y hx hy
  rw [e _ hx,e _ hy,eq _ _ (mg.2 _ hx).1 (mg.2 _ hy).1,eq' _ _ hx hy]
  exact (ker _ _ hx hy).symm

/-- Adapter to the upstream statement itself, on its original membership model. -/
theorem sharpBridge (Q : QuotientZero M q) (qhc : IU611.QHC M) : SharpHC M q := by
  have h := from611 M
  obtain ⟨c,r,w,hc,hr,hw,sub,no,_,_,equiv⟩ := qhc
  obtain ⟨g,mg,gi,go⟩ := equinumQuotient hc hr Q
  have fwd : M.AtMost r q := ⟨g,mg,gi⟩
  have back := h.invInjection mg gi go
  refine ⟨M.omegaOne,w,nextOmega M,hw,fun a ha => (hcBridge M a).mp (sub _ ha),
    ?_,fun e => no (h.trans fwd e)⟩
  intro s hs
  obtain ⟨p,t⟩ := equiv s (fun a ha => (hcBridge M a).mpr (hs _ ha))
  have imp : ¬ M.AtMost q s ↔ ¬ M.AtMost r s :=
    ⟨fun n v => n (h.trans back v),fun n v => n (h.trans fwd v)⟩
  exact ⟨imp.trans (p.trans h.simultaneousBridge),h.simultaneousBridge.symm.trans t⟩

end
end IU621
