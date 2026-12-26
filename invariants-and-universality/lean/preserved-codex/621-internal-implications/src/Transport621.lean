import SharpBridge621
open IU16410
namespace IU621
universe u
variable {M : Sets.{u}} {P f g x y n m F R A B T : M.obj}

theorem ZF.preRelation (h : ZF M) (mf : M.Map f (Cantor M) A)
    (mg : M.Map g (Cantor M) B) (R : M.obj) :
    ∃ T, ∀ x y, M.mem x (Cantor M) → M.mem y (Cantor M) →
      (M.atPair T x y ↔ M.atPair R (M.app f x) (M.app g y)) := by
  let D := fun (_ x y : M.obj) => ∃ a b, M.atPair f x a ∧ M.atPair g y b ∧ M.atPair R a b
  have d : D3 M D := by
    intro C _ x y _ hx hy
    unfold D
    apply Ctx.ex
    apply Ctx.ex
    have a := Ctx.lift C.head
    have b := C.next.head
    exact Ctx.conj (Ctx.edge h (Ctx.const _ _) (Ctx.lift (Ctx.lift hx)) a)
      (Ctx.conj (Ctx.edge h (Ctx.const _ _) (Ctx.lift (Ctx.lift hy)) b)
        (Ctx.edge h (Ctx.const _ _) a b))
  obtain ⟨G,_,ev⟩ := h.relations M.omega (Cantor M) d
  refine ⟨M.app G M.empty,?_⟩
  intro x y hx hy
  refine (ev _ h.zero x y hx hy).trans ⟨?_,
    fun e => ⟨_,_,(mf.2 x hx).2,(mg.2 y hy).2,e⟩⟩
  rintro ⟨_,_,xa,yb,e⟩
  rw [(h.map_eval mf xa).2,(h.map_eval mg yb).2]
  exact e

def Direct (M : Sets.{u}) (f R a b : M.obj) : Prop :=
  ∃ x y, M.atPair f x a ∧ M.atPair f y b ∧ M.atPair R x y

theorem ZF.directDef (h : ZF M) (f : M.obj) : D3 M (Direct M f) := by
  intro C r a b hr ha hb
  unfold Direct
  apply Ctx.ex
  apply Ctx.ex
  have x := Ctx.lift C.head
  have y := C.next.head
  exact Ctx.conj (Ctx.edge h (Ctx.const _ _) x (Ctx.lift (Ctx.lift ha)))
    (Ctx.conj (Ctx.edge h (Ctx.const _ _) y (Ctx.lift (Ctx.lift hb)))
      (Ctx.edge h (Ctx.lift (Ctx.lift hr)) x y))

theorem Homeo.direct (u : Homeo M P f) (h : ZF M) (R : M.obj)
    (hx : M.mem x (Cantor M)) (hy : M.mem y (Cantor M)) :
    Direct M f R (M.app f x) (M.app f y) ↔ M.atPair R x y := by
  refine ⟨?_,fun e => ⟨x,y,(u.map.2 _ hx).2,(u.map.2 _ hy).2,e⟩⟩
  rintro ⟨a,b,xa,yb,e⟩
  obtain ⟨ha,ex⟩ := h.map_eval u.map xa
  obtain ⟨hb,ey⟩ := h.map_eval u.map yb
  rw [← u.inj _ _ ha hx ex,← u.inj _ _ hb hy ey]
  exact e

theorem Homeo.back2 (u : Homeo M P f) (h : ZF M)
    (hx : M.mem x (Cantor M)) (hy : M.mem y (Cantor M)) (hn : M.mem n M.omega) :
    ∃ m, M.mem m M.omega ∧ ∀ a b, M.mem a P → M.mem b P →
      Near M (M.app f x) m a → Near M (M.app f y) m b →
      ∃ v w, M.mem v (Cantor M) ∧ M.mem w (Cantor M) ∧ Near M x n v ∧ Near M y n w ∧
        M.app f v = a ∧ M.app f w = b := by
  obtain ⟨l,hl,v⟩ := u.backward _ _ hx hn
  obtain ⟨k,hk,w⟩ := u.backward _ _ hy hn
  obtain ⟨m,hm,lm,km⟩ := h.upper hl hk
  refine ⟨m,hm,?_⟩
  intro a b ha hb
  obtain ⟨c,hc,rfl⟩ := u.onto _ ha
  obtain ⟨d,hd,rfl⟩ := u.onto _ hb
  exact fun ac bd => ⟨_,_,hc,hd,v _ hc (ac.cut lm),w _ hd (bd.cut km),rfl,rfl⟩

theorem Homeo.pushNowhere (u : Homeo M P f) (h : ZF M) (thin : Nowhere M (Cantor M) R)
    (ev : ∀ x y, M.mem x (Cantor M) → M.mem y (Cantor M) →
      (M.atPair T (M.app f x) (M.app f y) ↔ M.atPair R x y)) : Nowhere M P T := by
  intro a b n ha hb hn
  obtain ⟨x,hx,rfl⟩ := u.onto _ ha
  obtain ⟨y,hy,rfl⟩ := u.onto _ hb
  obtain ⟨c,d,l,hc,hd,hl,_,xc,yd,no⟩ := thin _ _ _ hx hy hn
  obtain ⟨k,hk,back⟩ := u.back2 h hc hd hl
  obtain ⟨m,hm,nm,km⟩ := h.upper hn hk
  refine ⟨_,_,m,(u.map.2 _ hc).1,(u.map.2 _ hd).1,hm,nm,
    u.forward _ _ _ hx hc hn xc,u.forward _ _ _ hy hd hn yd,?_⟩
  intro a b ha hb ca db e
  obtain ⟨v,w,hv,hw,cv,dw,rfl,rfl⟩ := back _ _ ha hb (ca.cut km) (db.cut km)
  exact no _ _ hv hw cv dw ((ev _ _ hv hw).mp e)

/-- Transport an internally coded open approximation and its entire
sequence of exceptional sets, using the same two coordinate maps. -/
theorem ZF.relativeBP (h : ZF M) (bp : ∀ T, BP M (Cantor M) T)
    (P R : M.obj) (pp : Perfect M P) : BP M P R := by
  obtain ⟨f,u,_⟩ := h.perfectHomeo pp
  obtain ⟨T,ev⟩ := h.preRelation u.map u.map R
  obtain ⟨O,F,op,cf,eq⟩ := bp T
  obtain ⟨G,mg,spec⟩ := h.relations (M.power (box M (Cantor M) (Cantor M))) (Cantor M)
    (h.directDef f)
  obtain ⟨H,mh,eh⟩ := h.comp cf.1 mg
  have cover (i) (hi : M.mem i M.omega) (x y)
      (hx : M.mem x (Cantor M)) (hy : M.mem y (Cantor M)) :
      M.atPair (M.app H i) (M.app f x) (M.app f y) ↔ M.atPair (M.app F i) x y := by
    rw [eh _ hi,spec _ (cf.1.2 _ hi).1 _ _ (pp.1 _ (u.map.2 _ hx).1)
      (pp.1 _ (u.map.2 _ hy).1),u.direct h _ hx hy]
  obtain ⟨L,_,dl⟩ := h.relations M.omega (Cantor M) (D := fun _ => Direct M f O)
    (fun C _ _ _ _ a b => h.directDef f _ _ _ _ (C.const _) a b)
  have openEq (x y) (hx : M.mem x (Cantor M)) (hy : M.mem y (Cantor M)) :
      M.atPair (M.app L M.empty) (M.app f x) (M.app f y) ↔ M.atPair O x y :=
    (dl _ h.zero _ _ (pp.1 _ (u.map.2 _ hx).1) (pp.1 _ (u.map.2 _ hy).1)).trans
      (u.direct h _ hx hy)
  refine ⟨M.app L M.empty,H,?_,⟨mh,fun i hi => u.pushNowhere h (cf.2 i hi) (cover i hi)⟩,?_⟩
  · intro a b ha hb e
    obtain ⟨x,hx,rfl⟩ := u.onto _ ha
    obtain ⟨y,hy,rfl⟩ := u.onto _ hb
    obtain ⟨n,hn,w⟩ := op _ _ hx hy ((openEq _ _ hx hy).mp e)
    obtain ⟨m,hm,back⟩ := u.back2 h hx hy hn
    refine ⟨m,hm,?_⟩
    intro a b ha hb xa yb
    obtain ⟨v,t,hv,ht,xv,yt,rfl,rfl⟩ := back _ _ ha hb xa yb
    exact (openEq _ _ hv ht).mpr (w _ _ hv ht xv yt)
  · intro a b ha hb free
    obtain ⟨x,hx,rfl⟩ := u.onto _ ha
    obtain ⟨y,hy,rfl⟩ := u.onto _ hb
    rw [← ev _ _ hx hy,openEq _ _ hx hy]
    exact eq _ _ hx hy (fun i hi e => free _ hi ((cover _ hi _ _ hx hy).mpr e))

end IU621
