import Baire621
open IU16410
namespace IU621
universe u

/-- A continuous open map from C to P², in basic neighborhoods. -/
structure Chart (M : Sets.{u}) (P D f : M.obj) : Prop where
  map : M.Map f (Cantor M) D
  cont : ∀ x a b n, M.mem x (Cantor M) → M.app f x = M.ordered a b → M.mem n M.omega →
    ∃ m, M.mem m M.omega ∧ ∀ y c d, M.mem y (Cantor M) → M.app f y = M.ordered c d →
      Near M x m y → Near M a n c ∧ Near M b n d
  op : ∀ x a b n, M.mem x (Cantor M) → M.app f x = M.ordered a b → M.mem n M.omega →
    ∃ m, M.mem m M.omega ∧ ∀ c d, M.mem c P → M.mem d P → Near M a m c → Near M b m d →
      ∃ y, M.mem y (Cantor M) ∧ Near M x n y ∧ M.app f y = M.ordered c d

/-- Elementary coding data for the category transfer. The intended
witnesses are a homeomorphism C ≃ P² and a list of the chart after
finite flips, indexed jointly with a natural number. No category,
readout, or uniform dependence on P is assumed here. -/
structure Atlas (M : Sets.{u}) (P D f L s : M.obj) : Prop where
  square : Product M P P D
  chart : Chart M P D f
  inj : M.InjOn f (Cantor M)
  onto : M.Onto f (Cantor M) D
  list : M.Map L M.omega (M.power (box M (Cantor M) D))
  index : M.Map s M.omega M.omega
  charts : ∀ i, M.mem i M.omega → Chart M P D (M.app L i)
  enumerate : ∀ x y m, M.mem x (Cantor M) → M.mem y (Cantor M) → EZero M x y →
    M.mem m M.omega → ∃ i, M.mem i M.omega ∧ M.app s i = m ∧ M.app (M.app L i) x = M.app f y

def Coding (M : Sets.{u}) : Prop :=
  ∀ P, Perfect M P → ∃ D f L s, Atlas M P D f L s

def SmallOne (M : Sets.{u}) (A : M.obj → Prop) : Prop :=
  ∀ x n, M.mem x (Cantor M) → M.mem n M.omega →
    ∃ y m, M.mem y (Cantor M) ∧ M.mem m M.omega ∧ M.sub n m ∧ Near M x n y ∧
      ∀ z, M.mem z (Cantor M) → Near M y m z → ¬ A z

variable {M : Sets.{u}} {P D f L s t n k i E R F : M.obj}

theorem Chart.pull (ch : Chart M P D f) (h : ZF M) (prod : Product M P P D)
    (small : Nowhere M P R) : SmallOne M (fun x => M.mem (M.app f x) R) := by
  intro x n hx hn
  obtain ⟨a,b,ha,hb,e⟩ := (prod _).mp (ch.map.2 _ hx).1
  obtain ⟨l,hl,op⟩ := ch.op _ _ _ _ hx e hn
  obtain ⟨c,d,m,hc,hd,hm,_,ac,bd,avoid⟩ := small a b l ha hb hl
  obtain ⟨y,hy,xy,ey⟩ := op _ _ hc hd ac bd
  obtain ⟨j,hj,cont⟩ := ch.cont _ _ _ _ hy ey hm
  obtain ⟨r,hr,nr,jr⟩ := h.upper hn hj
  refine ⟨y,r,hy,hr,nr,xy,?_⟩
  intro z hz yz
  obtain ⟨u,v,hu,hv,ez⟩ := (prod _).mp (ch.map.2 _ hz).1
  obtain ⟨cu,dv⟩ := cont _ _ _ hz ez (yz.cut jr)
  change ¬ M.mem (M.app f z) R
  rw [ez]
  exact avoid _ _ hu hv cu dv

theorem Atlas.push (A : Atlas M P D f L s) (h : ZF M) (U : M.obj)
    (du : DenseOpen M (Cantor M) U)
    (rel : ∀ a b, M.mem a P → M.mem b P → M.atPair R a b →
      ∃ x, M.mem x (Cantor M) ∧ M.app f x = M.ordered a b ∧ ¬ M.mem x U) :
    Nowhere M P R := by
  intro a b n ha hb hn
  obtain ⟨x,hx,ex⟩ := A.onto _ ((A.square.pair h).mpr ⟨ha,hb⟩)
  obtain ⟨l,hl,cont⟩ := A.chart.cont _ _ _ _ hx ex hn
  obtain ⟨y,hy,xy⟩ := du.2.2 _ hx _ hl
  have real := du.1 _ hy
  obtain ⟨c,d,hc,hd,ey⟩ := (A.square _).mp (A.chart.map.2 _ real).1
  obtain ⟨ac,bd⟩ := cont _ _ _ real ey xy
  obtain ⟨m,hm,inside⟩ := du.2.1 y hy
  obtain ⟨j,hj,op⟩ := A.chart.op _ _ _ _ real ey hm
  obtain ⟨r,hr,nr,jr⟩ := h.upper hn hj
  refine ⟨c,d,r,hc,hd,hr,nr,ac,bd,?_⟩
  intro v w hv hw cv dw e
  obtain ⟨z,hz,yz,ez⟩ := op _ _ hv hw (cv.cut jr) (dw.cut jr)
  obtain ⟨t,ht,et,no⟩ := rel _ _ hv hw e
  exact no (A.inj _ _ hz ht (ez.trans et.symm) ▸ inside _ hz yz)

theorem ZF.avoid (h : ZF M) (myc : Mycielski M) {B : M.obj → M.obj → Prop}
    (db : D2 M B) (nb : ∀ i, M.mem i M.omega → SmallOne M (B i)) :
    ∃ x, M.mem x (Cantor M) ∧ ∀ i, M.mem i M.omega → ¬ B i x := by
  have dd : D3 M (fun i x _ => B i x) :=
    fun C _ _ _ hi hx _ => db C _ _ hi hx
  obtain ⟨F,mf,ev⟩ := h.relations M.omega (Cantor M) dd
  have cover : Cover M (Cantor M) F := by
    refine ⟨mf,?_⟩
    intro i hi x y n hx hy hn
    obtain ⟨z,m,hz,hm,nm,xz,out⟩ := nb i hi x n hx hn
    exact ⟨z,y,m,hz,hy,hm,nm,xz,fun _ _ => Iff.rfl,
      fun _ _ ha hb za _ e => out _ ha za ((ev i hi _ _ ha hb).mp e)⟩
  obtain ⟨x,j,hx,_,c,cross,_⟩ := myc _ F h.perfect cover M.empty M.empty M.empty
    h.emptyReal h.emptyReal h.zero
  exact ⟨x,hx,fun i hi e => (cross _ h.emptyReal).2 _ hi
    ((ev i hi _ _ hx (c.1.2 _ h.emptyReal).1).mpr e)⟩

def AvoidTest (M : Sets.{u}) (L s t F i x : M.obj) : Prop :=
  Miss M t i x ∨ ∃ g z m N, M.atPair L i g ∧ M.atPair g x z ∧
    M.atPair s i m ∧ M.atPair F m N ∧ M.mem z N

theorem ZF.test (h : ZF M) (L s t F : M.obj) : D2 M (AvoidTest M L s t F) := by
  intro C i x hi hx
  unfold AvoidTest
  refine Ctx.disj (h.miss _ _ _ _ hi hx) ?_
  apply Ctx.ex
  apply Ctx.ex
  apply Ctx.ex
  apply Ctx.ex
  have g := Ctx.lift (Ctx.lift (Ctx.lift C.head))
  have z := Ctx.lift (Ctx.lift C.next.head)
  have m := Ctx.lift C.next.next.head
  have N := C.next.next.next.head
  have v := Ctx.lift (Ctx.lift (Ctx.lift (Ctx.lift hi)))
  exact Ctx.conj (Ctx.edge h (Ctx.const _ _) v g)
    (Ctx.conj (Ctx.edge h g (Ctx.lift (Ctx.lift (Ctx.lift (Ctx.lift hx)))) z)
      (Ctx.conj (Ctx.edge h (Ctx.const _ _) v m) (Ctx.conj (Ctx.edge h (Ctx.const _ _) m N)
        (Ctx.mem z N))))

theorem Atlas.clean (A : Atlas M P D f L s) (h : ZF M) (myc : Mycielski M)
    (dt : DenseSequence M t) (cf : Cover M P F) :
    ∃ x, M.mem x (Cantor M) ∧ Meets M t x ∧ ∀ y, M.mem y (Cantor M) → EZero M x y →
      ∀ m, M.mem m M.omega → ¬ M.mem (M.app f y) (M.app F m) := by
  have nb (i) (hi : M.mem i M.omega) : SmallOne M (AvoidTest M L s t F i) := by
    intro x n hx hn
    have dense := dt.2 _ hi
    obtain ⟨y,hy,xy⟩ := dense.2.2 _ hx _ hn
    obtain ⟨l,hl,inside⟩ := dense.2.1 _ hy
    obtain ⟨j,hj,nj,lj⟩ := h.upper hn hl
    have small := (A.charts _ hi).pull h A.square (cf.2 _ (A.index.2 _ hi).1)
    obtain ⟨z,m,hz,hm,jm,yz,out⟩ := small y j (dense.1 _ hy) hj
    refine ⟨z,m,hz,hm,fun _ e => jm _ (nj _ e),xy.chain (yz.cut nj),?_⟩
    rintro w hw zw (e|⟨g,v,r,N,hg,hv,hr,hN,e⟩)
    · exact dt.noMiss h (inside _ hw ((yz.chain (zw.cut jm)).cut lj)) e
    · rw [← (h.map_eval A.list hg).2] at hv
      rw [← (h.map_eval A.index hr).2] at hN
      exact out _ hw zw (by
        change M.mem (M.app (M.app L i) w) (M.app F (M.app s i))
        rw [(h.map_eval (A.charts _ hi).map hv).2,(h.map_eval cf.1 hN).2]
        exact e)
  obtain ⟨x,hx,good⟩ := h.avoid myc (h.test L s t F) nb
  refine ⟨x,hx,?_,?_⟩
  · intro i hi
    exact Classical.byContradiction fun no => good _ hi (.inl ⟨_,(dt.1.2 _ hi).2,no⟩)
  · intro y hy rel m hm e
    obtain ⟨i,hi,ei,ex⟩ := A.enumerate _ _ _ hx hy rel hm
    exact good i hi (.inr ⟨_,_,m,_,(A.list.2 _ hi).2,
      (h.edge_iff (A.charts _ hi).map _ _).mpr ⟨hx,ex⟩,
      (h.edge_iff A.index _ _).mpr ⟨hi,ei⟩,(cf.1.2 _ hm).2,e⟩)

end IU621
