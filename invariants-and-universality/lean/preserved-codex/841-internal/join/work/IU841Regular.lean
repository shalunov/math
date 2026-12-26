import IU841Fair

open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

variable {r p a : M} {D : M → Prop} {X : M}

theorem lawMono (h : d.Inputs K) (n : IU842.named D) (F : IU842.Field d.w X D)
    (l : d.law D p) {a b u v : M} (au : ap p a u) (bv : ap p b v)
    (ab : sub a b) : le u v := by
  obtain ⟨m,c⟩ := toCuts h n l.1
  have lm := (c.law h F).mp l
  obtain ⟨s,as'⟩ := lm.1.val (apTyped l.1.1 au).1
  obtain ⟨t,bt⟩ := lm.1.val (apTyped l.1.1 bv).1
  exact (matchOrder h (c.matchAt au as') (c.matchAt bv bt)).mpr
    ((zf842 h.zf).lawMono F lm as' bt ab)

theorem completionBrackets (h : d.Inputs K) (lr : d.law d.bor r) :
    ∃ ρ, d.raw ρ ∧ ∀ a v, ap ρ a v →
      ∃ l u, ap r l v ∧ ap r u v ∧ sub l a ∧ sub a u := by
  have z := zf842 h.zf
  obtain ⟨m,cm⟩ := toCuts h (nativeBor h).1 lr.1
  have lm := (cm.law h (nativeBor h).2).mp lr
  obtain ⟨P,f,g,c⟩ := chart h
  obtain ⟨p,lp,tr⟩ := lawF h c lm
  obtain ⟨q,lq,bq⟩ := z.completedLaw (ad842 h.zf h.ad) c.space lp
  have meas : ∀ a, IU842.allY d.C a → pulls g (IU842.allY P) a := by
    intro a _
    obtain ⟨U,iv⟩ := z.inverseExists (fn842.mpr c.toGraph) a
    exact ⟨U,iv,invInside c.toGraph iv⟩
  obtain ⟨t,lt,tt⟩ := mapLaw h.zf (z.fullField P) (allNamed h.zf d.C) c.toGraph meas
    (fun _ u => (z.empty _ u).elim) lq
  obtain ⟨ρ,ct⟩ := fromCuts h (allNamed h.zf d.C) lt.1
  refine ⟨ρ,(ct.law h (z.fullField d.C)).mpr lt,?_⟩
  intro a v av
  have ac := (apTyped ct.code.1 av).1
  obtain ⟨s,as'⟩ := lt.1.val ac
  have vs := ct.matchAt av as'
  obtain ⟨U,iu,_⟩ := meas a ac
  obtain ⟨B,H,bs,hs,bu,uh⟩ := bq U s ((tt a U s ac iu).mp as')
  obtain ⟨l,il,_⟩ := borF h c B (lp.1.typed bs).1
  obtain ⟨u,ih,_⟩ := borF h c H (lp.1.typed hs).1
  refine ⟨l,u,cm.backward h ((tr B l s (lp.1.typed bs).1 il).mp bs) vs,
    cm.backward h ((tr H u s (lp.1.typed hs).1 ih).mp hs) vs,?_,?_⟩
  · intro x xl
    obtain ⟨y,xy,yb⟩ := (il _).mp xl
    have yx := (c.reverse _ _).mpr ((c.forward _ _).mp xy)
    exact (invMem c.toGraph iu yx).mp (bu y yb)
  · intro x xa
    obtain ⟨y,⟨_,xy⟩,_⟩ := c.toSubset.2 _ (ac x xa)
    have yx := (c.reverse _ _).mpr ((c.forward _ _).mp xy)
    exact (ih _).mpr ⟨y,xy,uh y ((iu y).mpr ⟨x,yx,xa⟩)⟩

theorem completion (h : d.Inputs K) (r : M) (lr : d.law d.bor r) :
    ∃ ρ, d.raw ρ ∧ (∀ a v, ap r a v → ap ρ a v) ∧
      ∀ a b u v, ap ρ a u → ap ρ b v → sub a b → le u v := by
  obtain ⟨ρ,lρ,br⟩ := completionBrackets h lr
  refine ⟨ρ,lρ,?_,fun _ _ _ _ au bv =>
    lawMono h (allNamed h.zf _) ((zf842 h.zf).fullField _) lρ au bv⟩
  intro a v av
  obtain ⟨w,⟨nw,aw⟩,_⟩ := lρ.1.2 a (apTyped lr.1.1 av).1.1
  obtain ⟨l,u,lw,uw,la,au⟩ := br _ _ aw
  obtain ⟨m,c⟩ := toCuts h (nativeBor h).1 lr.1
  have lm := (c.law h (nativeBor h).2).mp lr
  obtain ⟨s,ls⟩ := lm.1.val (apTyped lr.1.1 lw).1
  obtain ⟨t,at'⟩ := lm.1.val (apTyped lr.1.1 av).1
  have ws := c.matchAt lw ls
  have us := c.forward h uw ws
  have e := (zf842 h.zf).antisymm
    ((zf842 h.zf).lawMono (nativeBor h).2 lm ls at' la)
    ((zf842 h.zf).lawMono (nativeBor h).2 lm at' us au)
  exact (matchBack h (lm.1.typed at').2).unique (e ▸ ws) (c.matchAt av at') ▸ aw

theorem traceExists (h : d.Inputs K) (r : M) (lr : d.law d.bor r) :
    ∃ p, d.finite p ∧ d.trace p r := by
  have z := zf842 h.zf
  obtain ⟨ρ,lρ,br⟩ := completionBrackets h lr
  obtain ⟨m,cm⟩ := toCuts h (allNamed h.zf d.C) lρ.1
  have lm := (cm.law h (z.fullField _)).mp lρ
  obtain ⟨t,⟨lt,_,lift⟩,_⟩ := z.pushExists (fn842.mpr h.quotientMap) lm
  obtain ⟨p,ct⟩ := fromCuts h (allNamed h.zf d.Y) lt.1
  refine ⟨p,(ct.law h (z.fullField _)).mpr lt,?_⟩
  intro a v av
  obtain ⟨A,iv⟩ := z.inverseExists (fn842.mpr h.quotientMap) a
  obtain ⟨s,as'⟩ := lt.1.val (apTyped ct.code.1 av).1
  obtain ⟨l,u,lv,uv,la,au⟩ := br A v (cm.backward h (lift a A s iv as') (ct.matchAt av as'))
  exact ⟨l,u,lv,uv,fun x xl => (iv _).mp (la _ xl),
    fun x y xy ya => au _ ((iv x).mpr ⟨y,xy,ya⟩)⟩

theorem closedBorel (h : d.Inputs K) (a : M) (ca : d.compact a) : d.bor a := by
  have z := zf842 h.zf
  obtain ⟨b,hb,eb⟩ := (z.fullField d.C).compl _ ca.1
  have op : IU822Internal.DiagProb.openCantor b := by
    refine ⟨(subset822 h _).mpr hb,?_⟩
    intro x hx
    obtain ⟨xc,xa⟩ := (eb x).mp ((memDef _ _).mp hx)
    obtain ⟨s,⟨n,hn,hs⟩,sx,ex⟩ := ca.2 x xc xa
    refine ⟨n,(nat822 h.zf _).mpr hn,?_⟩
    intro y hy e
    have yc := (binary822 h _).mp hy
    exact (memDef _ _).mpr ((eb _).mpr ⟨yc,fun ya => ex y ya
      ((prefixAgrees h xc hs sx yc).mpr e)⟩)
  obtain ⟨A,ba,ea⟩ := (nativeBor h).2.compl _ ((bor822 h b).mp (op.borel (zf822 h.zf)))
  have eq := h.zf.ext A a fun x => (ea x).trans
    ⟨fun ⟨xc,xb⟩ => by by_contra na; exact xb ((eb _).mpr ⟨xc,na⟩),
      fun xa => ⟨ca.1 _ xa,fun xb => ((eb _).mp xb).2 xa⟩⟩
  exact eq ▸ ba

theorem regularity (h : d.Inputs K) : d.Regularity := by
  have z := zf842 h.zf
  refine ⟨traceExists h,closedBorel h,fun _ l _ _ _ _ au bv =>
    lawMono h (nativeBor h).1 (nativeBor h).2 l au bv,?_,
    fun _ l _ _ _ _ au bv => lawMono h (allNamed h.zf _) (z.fullField _) l au bv⟩
  intro r lr a u v au nv ub
  obtain ⟨m,cm⟩ := toCuts h (nativeBor h).1 lr.1
  have lm := (cm.law h (nativeBor h).2).mp lr
  obtain ⟨P,f,g,c⟩ := chart h
  obtain ⟨p,lp,tr⟩ := lawF h c lm
  have ba := (apTyped lr.1.1 au).1
  obtain ⟨s,as'⟩ := lm.1.val ba
  obtain ⟨A,ia,bA⟩ := borG h c a ba
  have iv := invOther c.toGraph c.toSubset
    (fun x y => (c.reverse _ _).trans (c.forward _ _).symm) ba.1 ia
  have ps := (tr _ _ _ bA iv).mpr as'
  obtain ⟨t,vt,_⟩ := matchExists h nv
  apply (matchOrder h (cm.matchAt au as') vt).mpr
  intro x xs
  obtain ⟨B,b,ck,ba',bb,xb⟩ := z.rawInnerRegular (ad842 h.zf h.ad) c.space lp
    ⟨A,A,ps,ps,IU842.sub.refl _,IU842.sub.refl _⟩ x xs
  obtain ⟨k,ik,bk⟩ := borF h c B (z.compactBorel ck)
  have ka : sub k a := by
    intro y yk
    obtain ⟨w,yw,wb⟩ := (ik _).mp yk
    exact (iv _).mpr ⟨w,yw,ba' _ wb⟩
  have kb := (tr _ _ _ (z.compactBorel ck) ik).mp bb
  obtain ⟨l,⟨_,kl⟩,_⟩ := lr.1.2 k bk
  exact (matchOrder h (cm.matchAt kl kb) vt).mp
    (ub k l (compactF h c ck ik) ka kl) x xb
end IU841.Link
