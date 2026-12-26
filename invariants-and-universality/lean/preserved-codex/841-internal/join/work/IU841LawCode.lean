import IU841Sum
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

variable {D : M → Prop} {p m f x a : M}

structure Coupled (d : Data M) (D : M → Prop) (p m : M) : Prop where
  code : fn D d.num p
  cut : fn D (IU842.cut d.z d.w) m
  matchAt : ∀ {a x v}, ap p a x → ap m a v → matchCut d x v

theorem toCuts (h : d.Inputs K) (n : IU842.named D) (hp : fn D d.num p) :
    ∃ m, Coupled d D p m := by
  obtain ⟨B,hB⟩ := n
  let R (i v : M) := ∃ x, IU842.G p i x ∧ matchCut d x v
  have : Nonempty M := ⟨d.z⟩
  have hd : IU842.D₂ R := by
    unfold IU842.D₂
    apply IU842.D.ex
    apply IU842.D.and
    · fm
    · exact (defMatch d).atArgs _ _
  obtain ⟨m,hm,e⟩ := (zf842 h.zf).assign B R hd (IU842.cut d.z d.w) (by
    intro i hi
    obtain ⟨x,⟨hx,ix⟩,_⟩ := hp.2 i ((hB _).mp hi)
    obtain ⟨a,ma,ua⟩ := matchExists h hx
    refine ⟨a,⟨x,ix,ma⟩,?_⟩
    rintro b ⟨y,iy,mb⟩
    obtain rfl := apUnique hp ix iy
    exact ua _ mb) (fun _ _ _ ⟨_,_,v⟩ => v.2.1)
  refine ⟨m,hp,fn842.mp (hm.dom (fun i => (hB i).symm)),?_⟩
  intro i x a ix ia
  obtain ⟨y,iy,my⟩ := ((e _ _).mp ia).2
  exact apUnique hp iy ix ▸ my

theorem fromCuts (h : d.Inputs K) (n : IU842.named D)
    (hm : IU842.fn m D (IU842.cut d.z d.w)) : ∃ p, Coupled d D p m := by
  obtain ⟨B,hB⟩ := n
  let R (i x : M) := ∃ v, IU842.G m i v ∧ matchCut d x v
  have : Nonempty M := ⟨d.z⟩
  have hd : IU842.D₂ R := by
    unfold IU842.D₂
    apply IU842.D.ex
    apply IU842.D.and
    · fm
    · exact (defMatch d).atArgs _ _
  obtain ⟨p,hp,e⟩ := (zf842 h.zf).assign B R hd d.num (by
    intro i hi
    obtain ⟨a,ia,_⟩ := hm.2 i ((hB _).mp hi)
    obtain ⟨x,mx,ux⟩ := matchBack h (hm.typed ia).2
    refine ⟨x,⟨a,ia,mx⟩,?_⟩
    rintro y ⟨b,ib,my⟩
    obtain rfl := apUnique (fn842.mp hm) ia ib
    exact ux _ my) (fun _ _ _ ⟨_,_,v⟩ => ((matchIff h).mp v).choose)
  refine ⟨p,fn842.mp (hp.dom (fun i => (hB i).symm)),fn842.mp hm,?_⟩
  intro i x a ix ia
  obtain ⟨b,ib,my⟩ := ((e _ _).mp ix).2
  exact apUnique (fn842.mp hm) ib ia ▸ my

theorem Coupled.forward (c : Coupled d D p m) (h : d.Inputs K)
    (e : ap p a x) {v : M} (t : matchCut d x v) : ap m a v := by
  obtain ⟨b,⟨_,ab⟩,_⟩ := c.cut.2 _ (apTyped c.code.1 e).1
  exact (matchExists h (apTyped c.code.1 e).2).unique (c.matchAt e ab) t ▸ ab

theorem Coupled.backward (c : Coupled d D p m) (h : d.Inputs K)
    (e : ap m a x) {v : M} (t : matchCut d v x) : ap p a v := by
  obtain ⟨b,⟨_,ab⟩,_⟩ := c.code.2 _ (apTyped c.cut.1 e).1
  exact (matchBack h (apTyped c.cut.1 e).2).unique (c.matchAt ab e) t ▸ ab

theorem Coupled.order (c : Coupled d D p m) (h : d.Inputs K) {u r : M}
    (c' : Coupled d D u r) : below p u ↔ IU842.leM m r := by
  constructor
  · intro e a x y mx ry
    obtain ⟨v,⟨_,pv⟩,_⟩ := c.code.2 a (apTyped c.cut.1 mx).1
    obtain ⟨w,⟨_,uw⟩,_⟩ := c'.code.2 a (apTyped c'.cut.1 ry).1
    exact (matchOrder h (c.matchAt pv mx) (c'.matchAt uw ry)).mp (e _ _ _ pv uw)
  · intro e a x y px uy
    obtain ⟨v,⟨_,mv⟩,_⟩ := c.cut.2 a (apTyped c.code.1 px).1
    obtain ⟨w,⟨_,rw⟩,_⟩ := c'.cut.2 a (apTyped c'.code.1 uy).1
    exact (matchOrder h (c.matchAt px mv) (c'.matchAt uy rw)).mpr (e _ _ _ mv rw)

theorem Coupled.sup (c : Coupled d D p m) (h : d.Inputs K)
    (hf : fn d.N D f) {v : M} (t : matchCut d x v) :
    d.supV (fun r => ∃ i b, ap f i b ∧ ap p b r) x ↔
      ∀ a, E a v ↔ ∃ i b s, ap f i b ∧ ap m b s ∧ E a s := by
  have : Nonempty M := ⟨d.z⟩
  constructor
  · intro sv
    let R (i s : M) := ∃ b, IU842.G f i b ∧ IU842.G m b s
    obtain ⟨L,hL⟩ := (zf842 h.zf).repl d.w R (by fm) (by
      intro i hi
      obtain ⟨b,⟨db,ib⟩,_⟩ := hf.2 i hi
      obtain ⟨s,bs,us⟩ := (fn842.mpr c.cut).2 b db
      refine ⟨s,⟨b,ib,bs⟩,?_⟩
      rintro r ⟨w,iw,wr⟩
      obtain rfl := apUnique hf ib iw
      exact us _ wr)
    obtain ⟨q,hq⟩ := (zf842 h.zf).supMass L ⟨v,t.2.1⟩ (by
      intro s hs
      obtain ⟨i,_,b,ib,bs⟩ := (hL _).mp hs
      obtain ⟨y,⟨_,by'⟩,_⟩ := c.code.2 b (apTyped hf.1 ib).2
      exact ⟨(apTyped c.cut.1 bs).2,(matchOrder h (c.matchAt by' bs) t).mp
        (sv.2.1 y ⟨i,b,ib,by'⟩)⟩)
    obtain ⟨y,my,_⟩ := matchBack h q.ok
    have vq : sub v q.val := by
      apply (matchOrder h t my).mp
      apply sv.2.2 y ((matchIff h).mp my).choose
      rintro r ⟨i,b,ib,br⟩
      obtain ⟨s,⟨_,bs⟩,_⟩ := c.cut.2 b (apTyped hf.1 ib).2
      exact (matchOrder h (c.matchAt br bs) my).mpr fun a ha =>
        (hq a).mpr ⟨s,(hL _).mpr ⟨i,(apTyped hf.1 ib).1,b,ib,bs⟩,ha⟩
    intro a
    constructor
    · intro av
      obtain ⟨s,hs,as'⟩ := (hq _).mp (vq _ av)
      obtain ⟨i,_,b,ib,bs⟩ := (hL _).mp hs
      exact ⟨i,b,s,ib,bs,as'⟩
    · rintro ⟨i,b,s,ib,bs,as'⟩
      obtain ⟨r,⟨_,br⟩,_⟩ := c.code.2 b (apTyped hf.1 ib).2
      exact (matchOrder h (c.matchAt br bs) t).mp (sv.2.1 r ⟨i,b,ib,br⟩) _ as'
  · intro eq
    refine ⟨((matchIff h).mp t).choose,?_,?_⟩
    · rintro r ⟨i,b,ib,br⟩
      obtain ⟨s,⟨_,bs⟩,_⟩ := c.cut.2 b (apTyped hf.1 ib).2
      exact (matchOrder h (c.matchAt br bs) t).mpr fun a ha =>
        (eq _).mpr ⟨i,b,s,ib,bs,ha⟩
    · intro y ny ub
      obtain ⟨w,mw,_⟩ := matchExists h ny
      apply (matchOrder h t mw).mpr
      intro a av
      obtain ⟨i,b,s,ib,bs,as'⟩ := (eq a).mp av
      obtain ⟨r,⟨_,br⟩,_⟩ := c.code.2 b (apTyped hf.1 ib).2
      exact (matchOrder h (c.matchAt br bs) mw).mp (ub _ ⟨i,b,ib,br⟩) _ as'
end IU841.Link
