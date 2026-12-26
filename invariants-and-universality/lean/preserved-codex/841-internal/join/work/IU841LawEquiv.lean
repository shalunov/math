import IU841LawCode
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

variable {D : M → Prop} {p m X : M}

theorem Coupled.law (c : Coupled d D p m) (h : d.Inputs K) (F : IU842.Field d.w X D) :
    d.law D p ↔ IU842.law d.z d.w D m := by
  constructor
  · intro l
    refine ⟨fn842.mpr c.cut,c.forward h l.2.1 (matchZero h),?_,?_⟩
    · intro a b e x y v ax by' ev dis un
      obtain ⟨r,⟨_,ar⟩,_⟩ := c.code.2 a (apTyped c.cut.1 ax).1
      obtain ⟨t,⟨_,bt⟩,_⟩ := c.code.2 b (apTyped c.cut.1 by').1
      obtain ⟨w,s,sw,ws,ps⟩ := l.2.2.1 _ _ _ _ ar bt
        (fun ⟨i,ia,ib⟩ => dis i ia ib)
      obtain rfl := h.zf.unique sw un
      exact (matchPlus h (c.matchAt ar ax) (c.matchAt bt by') (c.matchAt ws ev)).mp ps
    · intro f a v hf ua av gr
      obtain ⟨b,x,ub,bx,sx⟩ := l.2.2.2 f (fn842.mp hf) gr
      obtain rfl := h.zf.unique ub ((toUn (fn842.mp hf)).mp ua)
      exact (c.sup h (fn842.mp hf) (c.matchAt bx av)).mp sx
  · intro l
    refine ⟨c.code,c.backward h l.2.1 (matchZero h),?_,?_⟩
    · intro a b x y ax by' dis
      have da := (apTyped c.code.1 ax).1
      have db := (apTyped c.code.1 by').1
      obtain ⟨e,de,un⟩ := (zf842 h.zf).fieldUnion F da db
      obtain ⟨v,⟨_,ev⟩,_⟩ := c.code.2 e de
      obtain ⟨r,ar⟩ := l.1.val da
      obtain ⟨s,bs⟩ := l.1.val db
      obtain ⟨t,et⟩ := l.1.val de
      exact ⟨e,v,un,ev,(matchPlus h (c.matchAt ax ar) (c.matchAt by' bs)
        (c.matchAt ev et)).mpr (l.2.2.1 _ _ _ _ _ _ ar bs et
          (fun i ia ib => dis ⟨i,ia,ib⟩) un)⟩
    · intro f hf gr
      obtain ⟨a,da,ua⟩ := F.unions _ (fn842.mpr hf)
      obtain ⟨v,⟨_,av⟩,_⟩ := c.code.2 a da
      obtain ⟨t,at'⟩ := l.1.val da
      exact ⟨a,v,(toUn hf).mp ua,av,(c.sup h hf (c.matchAt av at')).mpr
        (l.2.2.2 _ _ _ (fn842.mpr hf) ua at' gr)⟩

theorem Coupled.prob (c : Coupled d D p m) (h : d.Inputs K) (F : IU842.Field d.w X D) :
    (d.law D p ∧ ap p X d.I) ↔ IU842.prob d.z d.w D X m := by
  constructor
  · rintro ⟨l,oi⟩
    obtain ⟨u,ou⟩ := (zf842 h.zf).oneExists
    exact ⟨(c.law h F).mp l,u,ou,c.forward h oi (matchOne h ou)⟩
  · rintro ⟨l,u,ou,xu⟩
    exact ⟨(c.law h F).mpr l,c.backward h xu (matchOne h ou)⟩

theorem allNamed (h : d.ZF) (X : M) : IU842.named (IU842.allY X) := h.power X

theorem Coupled.rep (h : d.Inputs K) (c : Coupled d (IU842.allY d.Y) p m) :
    d.represented p ↔ cutRep d m := by
  have b := nativeBor h
  have F := (zf842 h.zf).fullField d.Y
  constructor
  · rintro ⟨lp,u,lu,br⟩
    obtain ⟨t,ct⟩ := toCuts h b.1 lu.1
    refine ⟨(c.law h F).mp lp,t,(ct.law h b.2).mp lu,?_⟩
    intro a v av
    obtain ⟨x,⟨_,ax⟩,_⟩ := c.code.2 a (apTyped c.cut.1 av).1
    obtain ⟨i,j,ix,jx,lo,hi⟩ := br a x ax
    exact ⟨i,j,ct.forward h ix (c.matchAt ax av),ct.forward h jx (c.matchAt ax av),lo,hi⟩
  · rintro ⟨lm,t,lt,br⟩
    obtain ⟨u,cu⟩ := fromCuts h b.1 lt.1
    refine ⟨(c.law h F).mpr lm,u,(cu.law h b.2).mpr lt,?_⟩
    intro a x ax
    obtain ⟨v,⟨_,av⟩,_⟩ := c.cut.2 a (apTyped c.code.1 ax).1
    obtain ⟨i,j,iv,jv,lo,hi⟩ := br a v av
    exact ⟨i,j,cu.backward h iv (c.matchAt ax av),cu.backward h jv (c.matchAt ax av),lo,hi⟩
end IU841.Link
