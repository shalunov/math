import Single621

open IU16410
namespace IU621
universe u
variable {M : Sets.{u}} [iu : IU611.ZF M] {x y n F : M.obj}

/-- Countable intersections of open dense sets meet each cylinder.
Every stage, including the test index, is an internal natural. -/
theorem ZF.singleAvoid (h : ZF M) {B : M.obj → M.obj → Prop} (db : D2 M B)
    (nb : ∀ i, M.mem i M.omega → SmallOne M (B i)) (x : M.obj) (hn : M.mem n M.omega) :
    ∃ y, M.mem y (Cantor M) ∧ Near M x n y ∧ ∀ i, M.mem i M.omega → ¬ B i y := by
  obtain ⟨L,N,I,ml,mn,mi,onto⟩ := h.basis
  have total (i) (hi : M.mem i M.omega) :
      ∃ j, M.mem j M.omega ∧ InStep M L N I B i j := by
    obtain ⟨hi',ei⟩ := mi.2 _ hi
    obtain ⟨hn',en⟩ := mn.2 _ hi
    obtain ⟨hl',el⟩ := ml.2 _ hi
    obtain ⟨y,m,_,hm,nm,e,no⟩ := nb _ hi' _ _ hl' hn'
    obtain ⟨j,hj,yz,ej,ej'⟩ := onto y _ _ (h.next hm) (h.next hi')
    have ms : M.sub m (M.succ m) := fun _ u => h.succMem.mpr (.inl u)
    refine ⟨j,hj,_,_,_,_,_,_,el,(ml.2 _ hj).2,en,(h.edge_iff mn _ _).mpr ⟨hj,ej⟩,ei,
      (h.edge_iff mi _ _).mpr ⟨hj,ej'⟩,rfl,?_,e.chain ((yz.cut ms).cut nm),?_⟩
    · exact h.succMem.mpr (IU611.ordinalSub (h.natTrans hn') (IU611.natOrdinal hm) nm).symm
    · exact fun _ hv zv => no _ hv ((yz.chain zv).cut ms)
  obtain ⟨g,mg,rule⟩ := h.naturalChoice (h.inStepDef L N I db) total
  obtain ⟨space,hb⟩ := IU611.powerMaps M.omega M.omega
  obtain ⟨p,mp,run⟩ := IU611.trajectories (B := space) hb mg
  obtain ⟨a,ha,xa,ea,za⟩ := onto x n M.empty hn h.zero
  let f := M.app p a
  have mf : M.Map f M.omega M.omega := (hb _).mp (mp.2 _ ha).1
  have w := run _ ha
  rw [IU611.getMap mp ha] at w
  have start : M.app f M.empty = a := (IU611.getMap mf h.zero).symm.trans w.1
  have advance (i) (hi : M.mem i M.omega) :
      M.app f (M.succ i) = M.app g (M.app f i) := by
    have e : IU611.get M f (M.succ i) = IU611.get M g (IU611.get M f i) := w.2 _ hi
    rw [IU611.getMap mf (h.next hi),IU611.getMap mf hi,IU611.getMap mg (mf.2 _ hi).1] at e
    exact e
  obtain ⟨l,ml',el⟩ := h.comp mf ml
  obtain ⟨m,mm',em⟩ := h.comp mf mn
  obtain ⟨s,ms',es⟩ := h.comp mf mi
  have step (i) (hi : M.mem i M.omega) :
      M.app s (M.succ i) = M.succ (M.app s i) ∧ M.mem (M.app m i) (M.app m (M.succ i)) ∧
      Near M (M.app l i) (M.app m i) (M.app l (M.succ i)) ∧
      ∀ y, M.mem y (Cantor M) → Near M (M.app l (M.succ i)) (M.app m (M.succ i)) y →
        ¬ B (M.app s i) y := by
    obtain ⟨_,_,_,_,_,_,u,v,c,d,r,t,e⟩ := rule _ (mf.2 _ hi).1
    rw [el _ hi,em _ hi,es _ hi,el _ (h.next hi),em _ (h.next hi),es _ (h.next hi),
      advance _ hi,(h.map_eval ml u).2,(h.map_eval ml v).2,(h.map_eval mn c).2,
      (h.map_eval mn d).2,(h.map_eval mi r).2,(h.map_eval mi t).2]
    exact e
  have index := h.along ms' (T := fun i j => j = i) (fun _ _ _ u v => Ctx.eq v u)
    (by rw [es _ h.zero,start,za]) (fun i hi ih => by rw [(step _ hi).1,ih])
  obtain ⟨y,hy,ne⟩ := h.chainLimit ml' mm' (fun i hi =>
    ⟨(step i hi).2.1,(step i hi).2.2.1⟩)
  refine ⟨y,hy,?_,fun i hi => ?_⟩
  · have e := ne _ h.zero
    rw [el _ h.zero,em _ h.zero,start,ea] at e
    exact xa.chain e
  · have t := (step _ hi).2.2.2 _ hy (ne _ (h.next hi))
    rw [index i hi] at t
    exact t

theorem ZF.singlePair (h : ZF M) (cf : Cover M (Cantor M) F)
    (hx : M.mem x (Cantor M)) (hy : M.mem y (Cantor M)) (hn : M.mem n M.omega) :
    ∃ a b, M.mem a (Cantor M) ∧ M.mem b (Cantor M) ∧ Near M x n a ∧ Near M y n b ∧
      ∀ i, M.mem i M.omega → ¬ M.atPair (M.app F i) a b := by
  obtain ⟨D,f,prod,ch,_,onto⟩ := h.perfectSquares _ h.perfect
  obtain ⟨z,hz,ez⟩ := onto _ ((prod.pair h).mpr ⟨hx,hy⟩)
  obtain ⟨m,hm,cont⟩ := ch.cont _ _ _ _ hz ez hn
  let B := fun i w => ∃ R t, M.atPair F i R ∧ M.atPair f w t ∧ M.mem t R
  have db : D2 M B := by
    intro C i w u v
    unfold B
    apply Ctx.ex
    apply Ctx.ex
    have r := Ctx.lift C.head
    have t := C.next.head
    exact Ctx.conj (Ctx.edge h (Ctx.const _ _) (Ctx.lift (Ctx.lift u)) r)
      (Ctx.conj (Ctx.edge h (Ctx.const _ _) (Ctx.lift (Ctx.lift v)) t) (Ctx.mem t r))
  have nb (i) (hi : M.mem i M.omega) : SmallOne M (B i) := by
    intro w k hw hk
    obtain ⟨a,l,ha,hl,kl,wa,no⟩ := ch.pull h prod (cf.2 i hi) _ _ hw hk
    refine ⟨a,l,ha,hl,kl,wa,?_⟩
    rintro b hb ab ⟨R,t,e,d,u⟩
    apply no _ hb ab
    rw [(h.map_eval ch.map d).2,(h.map_eval cf.1 e).2]
    exact u
  obtain ⟨w,hw,zw,no⟩ := h.singleAvoid db nb z hm
  obtain ⟨a,b,ha,hb,e⟩ := (prod _).mp (ch.map.2 _ hw).1
  obtain ⟨xa,yb⟩ := cont _ _ _ hw e zw
  refine ⟨a,b,ha,hb,xa,yb,fun i hi edge =>
    no _ hi ⟨_,_,(cf.1.2 _ hi).2,(ch.map.2 _ hw).2,?_⟩⟩
  rw [e]
  exact edge

theorem ZF.singleBaire (h : ZF M) : BairePairs M := by
  intro t u ht hu
  obtain ⟨F,mf,rule⟩ := h.relations M.omega (Cantor M) (h.exception t u)
  have cover : Cover M (Cantor M) F :=
    ⟨mf,fun i hi => h.exceptionsNowhere ht hu hi (rule i hi)⟩
  obtain ⟨x,y,hx,hy,_,_,avoid⟩ := h.singlePair cover h.emptyReal h.emptyReal h.zero
  have ok (i) (hi : M.mem i M.omega) : ¬ Exception M t u i x y :=
    fun e => avoid i hi ((rule i hi x y hx hy).mpr e)
  refine ⟨x,y,hx,hy,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact Classical.byContradiction fun ne => ok i hi (.inl (.inl ⟨_,(ht.1.2 _ hi).2,ne⟩))
  · intro i hi
    exact Classical.byContradiction fun ne => ok i hi (.inr (.inl (.inl ⟨_,(ht.1.2 _ hi).2,ne⟩)))
  · intro i hi
    exact Classical.byContradiction fun ne => ok i hi (.inl (.inr ⟨_,(hu.1.2 _ hi).2,ne⟩))
  · intro i hi
    exact Classical.byContradiction fun ne => ok i hi (.inr (.inl (.inr ⟨_,(hu.1.2 _ hi).2,ne⟩)))
  · rintro ⟨i,hi,tail⟩
    exact ok i hi (.inr (.inr tail))

end IU621
