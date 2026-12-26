import Charts621
open IU16410
namespace IU621
universe u

def Ordered (M : Sets.{u}) (q : M.obj) : Prop :=
  ∀ k, M.Ordinal k → Readout M q (M.power k)

def Hit (M : Sets.{u}) (E f a i : M.obj) : Prop :=
  ∃ y z R, M.mem y a ∧ M.atPair f y z ∧ M.atPair E i R ∧ M.mem z R

variable {M : Sets.{u}} {P D f L s t n k i E R F q : M.obj}

theorem Ordered.ord (o : Ordered M q) (h : ZF M) (Q : QuotientZero M q)
    (myc : Mycielski M) (i) (hi : M.Ordinal i) : Readout M q i := by
  intro f mf
  have mf' : M.Map f q (M.power i) :=
    ⟨mf.1,fun x hx => ⟨(h.power _ _).mpr (hi.1 _ (mf.2 _ hx).1),(mf.2 _ hx).2⟩⟩
  obtain ⟨v,t,_,dt,ev⟩ := o i hi f mf'
  obtain ⟨a,_,ga,_⟩ := (myc.baire h).classes h dt dt
  exact ⟨v,t,ev _ ga ▸ (mf.2 _ (ga.mem Q)).1,dt,ev⟩

theorem ZF.hit (h : ZF M) (E f : M.obj) : D2 M (Hit M E f) := by
  intro C a i ha hi
  unfold Hit
  apply Ctx.ex
  apply Ctx.ex
  apply Ctx.ex
  have y := Ctx.lift (Ctx.lift C.head)
  have z := Ctx.lift C.next.head
  have r := C.next.next.head
  exact Ctx.conj (Ctx.mem y (Ctx.lift (Ctx.lift (Ctx.lift ha))))
    (Ctx.conj (Ctx.edge h (Ctx.const _ _) y z)
      (Ctx.conj (Ctx.edge h (Ctx.const _ _) (Ctx.lift (Ctx.lift (Ctx.lift hi))) r)
        (Ctx.mem z r)))

theorem ZF.hitMap (h : ZF M) (q k E f : M.obj) :
    ∃ g, M.Map g q (M.power k) ∧ ∀ a, M.mem a q → ∀ i,
      M.mem i (M.app g a) ↔ M.mem i k ∧ Hit M E f a i := by
  let T := fun a v => ∀ i, M.mem i v ↔ M.mem i k ∧ Hit M E f a i
  have dt : D2 M T := by
    intro C a v ha hv
    unfold T
    apply Ctx.all
    exact Ctx.iff (Ctx.mem C.head (Ctx.lift hv)) (Ctx.conj (Ctx.mem C.head (Ctx.const _ _))
      (h.hit E f _ _ _ (Ctx.lift ha) C.head))
  apply h.graph q (M.power k) dt
  intro a _
  obtain ⟨v,hv⟩ := h.sep k (P := Hit M E f a)
    (fun C _ hi => h.hit E f _ _ _ (C.const a) hi)
  exact ⟨v,(h.power _ _).mpr (fun _ e => ((hv _).mp e).1),hv,
    fun _ _ e => h.ext _ _ (fun i => (e i).trans (hv i).symm)⟩

theorem Atlas.emptyReadout (A : Atlas M P D f L s) (h : ZF M) (myc : Mycielski M)
    (Q : QuotientZero M q) (o : Ordered M q) (hk : M.Ordinal k)
    (me : M.Map E k (M.power (box M (Cantor M) (Cantor M))))
    (thin : ∀ i, M.mem i k → Thin M P (M.app E i)) :
    ∃ t, DenseSequence M t ∧ ∀ x, M.mem x (Cantor M) → Meets M t x →
      ∀ i, M.mem i k → ¬ M.mem (M.app f x) (M.app E i) := by
  obtain ⟨g,mg,ev⟩ := h.hitMap q k E f
  obtain ⟨v,t,_,dt,constant⟩ := o k hk g mg
  have empty (i) (hi : M.mem i k) : ¬ M.mem i v := by
    intro e
    obtain ⟨F,mf,cover⟩ := thin _ hi
    obtain ⟨x,hx,xt,avoid⟩ := A.clean h myc dt mf
    obtain ⟨a,ea⟩ := h.hasEclass x
    have generic : GenericClass M t a := ⟨x,hx,xt,ea⟩
    rw [← constant a generic] at e
    obtain ⟨_,y,z,r,hy,ez,er,rel⟩ := (ev _ (generic.mem Q) i).mp e
    obtain ⟨my,xy⟩ := (ea y).mp hy
    rw [← (h.map_eval A.chart.map ez).2,← (h.map_eval me er).2] at rel
    obtain ⟨u,w,hu,hw,ey⟩ := (A.square _).mp (A.chart.map.2 _ my).1
    rw [ey] at rel
    obtain ⟨m,hm,hit⟩ := cover u w hu hw rel
    exact avoid _ my xy _ hm (by rw [ey]; exact hit)
  refine ⟨t,dt,?_⟩
  intro x hx xt i hi hit
  obtain ⟨a,ea⟩ := h.hasEclass x
  have generic : GenericClass M t a := ⟨x,hx,xt,ea⟩
  have ax := (ea x).mpr ⟨hx,M.empty,h.zero,fun _ _ _ => Iff.rfl⟩
  apply empty i hi
  rw [← constant _ generic]
  exact (ev _ (generic.mem Q) _).mpr
    ⟨hi,x,_,_,ax,(A.chart.map.2 _ hx).2,(me.2 _ hi).2,hit⟩

def ImageMiss (M : Sets.{u}) (f t i a b : M.obj) : Prop :=
  ∃ x z, M.atPair f x z ∧ z = M.ordered a b ∧ Miss M t i x

theorem ZF.imageMiss (h : ZF M) (f t : M.obj) : D3 M (ImageMiss M f t) := by
  intro C i a b hi ha hb
  unfold ImageMiss
  apply Ctx.ex
  apply Ctx.ex
  have x := Ctx.lift C.head
  have z := C.next.head
  exact Ctx.conj (Ctx.edge h (Ctx.const _ _) x z)
    (Ctx.conj (Ctx.orderedEq h z (Ctx.lift (Ctx.lift ha)) (Ctx.lift (Ctx.lift hb)))
      (h.miss t _ _ _ (Ctx.lift (Ctx.lift hi)) x))

/-- Well-ordered unions on P² follow from a single powerset readout.
A single exceptional cover for each row is used locally in the
contradiction. No family of witnesses indexed by the ordinal is chosen. -/
theorem Ordered.thinUnion (o : Ordered M q) (h : ZF M) (Q : QuotientZero M q)
    (myc : Mycielski M) (code : Coding M) (hk : M.Ordinal k)
    (me : M.Map E k (M.power (box M (Cantor M) (Cantor M))))
    (pp : Perfect M P) (un : RestrictedUnion M k E P R)
    (thin : ∀ i, M.mem i k → Thin M P (M.app E i)) : Thin M P R := by
  obtain ⟨D,f,L,s,A⟩ := code P pp
  obtain ⟨t,dt,avoid⟩ := A.emptyReadout h myc Q o hk me thin
  obtain ⟨F,mf,ev⟩ := h.relations M.omega (Cantor M) (h.imageMiss f t)
  refine ⟨F,⟨mf,?_⟩,?_⟩
  · intro i hi
    apply A.push h _ (dt.2 _ hi)
    intro a b ha hb e
    obtain ⟨x,z,hz,ez,v,hv,no⟩ := (ev _ hi _ _ (pp.1 _ ha) (pp.1 _ hb)).mp e
    obtain ⟨hx,ex⟩ := h.map_eval A.chart.map hz
    exact ⟨x,hx,ex.trans ez,fun mem => no ((h.map_eval dt.1 hv).2 ▸ mem)⟩
  · intro a b ha hb rel
    obtain ⟨x,hx,ex⟩ := A.onto _ ((A.square.pair h).mpr ⟨ha,hb⟩)
    obtain ⟨_,_,i,hi,ei⟩ := (un.2 _ _).mp rel
    apply Classical.byContradiction
    intro no
    have meet : Meets M t x := by
      intro m hm
      apply Classical.byContradiction
      intro miss
      exact no ⟨m,hm,(ev _ hm _ _ (pp.1 _ ha) (pp.1 _ hb)).mpr
        ⟨x,_,(A.chart.map.2 _ hx).2,ex,_,(dt.1.2 _ hm).2,miss⟩⟩
    exact avoid _ hx meet _ hi (by rw [ex]; exact ei)

end IU621
