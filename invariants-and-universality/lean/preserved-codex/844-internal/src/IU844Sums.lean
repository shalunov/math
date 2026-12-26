import IU844Cuts
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
attribute [local instance] donorStructure
variable {z o w c b C Y q f g m x y a t d h j n i s v p D X E U F K r A T B V k ρ τ ε : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3800000

namespace Bridge
variable (Lk : Bridge z w)
include Lk

theorem sum (q r : IU842.Q Lk.donor) (op : Ordered q.n.val q.d.val p)
    (ot : Ordered r.n.val r.d.val t) :
    FSum w p t s ↔ Ordered (q+r).n.val (q+r).d.val s := by
  constructor
  · rintro ⟨a,b,c,d,u,v,i,j,⟨_,_,_,o⟩,⟨_,_,_,o'⟩,uw,vw,m,k,l,f,iw,jw,_,ord⟩
    obtain ⟨rfl,rfl⟩ := op.inj o
    obtain ⟨rfl,rfl⟩ := ot.inj o'
    obtain rfl := m.unique (Lk.mul q.n r.d) Lk.zf Lk.hw uw (q.n*r.d).nat
    obtain rfl := k.unique (Lk.mul r.n q.d) Lk.zf Lk.hw vw (r.n*q.d).nat
    obtain rfl := l.unique (Lk.add (q.n*r.d) (r.n*q.d)) Lk.zf Lk.hw iw (q+r).n.nat
    obtain rfl := f.unique (Lk.mul q.d r.d) Lk.zf Lk.hw jw (q+r).d.nat
    exact ord
  · exact fun h => ⟨_,_,_,_,_,_,_,_,Lk.rat q op,Lk.rat r ot,(q.n*r.d).nat,
      (r.n*q.d).nat,Lk.mul q.n r.d,Lk.mul r.n q.d,Lk.add (q.n*r.d) (r.n*q.d),
        Lk.mul q.d r.d,Lk.rat (q+r) h⟩

theorem plus (cx : FiniteReal w x) (cy : FiniteReal w y) (cr : FiniteReal w r) :
    RSum w x y r ↔ IU842.plus z w x y r := by
  rw [Lk.donor.plus_iff_rational (Lk.real.mp cx) (Lk.real.mp cy)]
  constructor
  · intro ad
    refine ⟨Lk.real.mp cr,?_⟩
    intro q
    obtain ⟨p,op⟩ := Lk.zf.ordered q.n.val q.d.val
    unfold IU842.addQ
    rw [← Lk.below q op,← Lk.below q op,← Lk.below q op,ad]
    apply or_congr_right
    apply or_congr_right
    constructor
    · rintro ⟨u,v,t,ux,vy,s,lt⟩
      obtain ⟨a,oa⟩ := Lk.present (cx.1 u ux)
      obtain ⟨b,ob⟩ := Lk.present (cy.1 v vy)
      exact ⟨a,b,(Lk.below a oa).1 ux,(Lk.below b ob).1 vy,
        (Lk.lt q (a+b) op ((Lk.sum a b oa ob).1 s)).1 lt⟩
    · rintro ⟨a,b,ax,by',lt⟩
      obtain ⟨u,oa⟩ := Lk.zf.ordered a.n.val a.d.val
      obtain ⟨v,ob⟩ := Lk.zf.ordered b.n.val b.d.val
      obtain ⟨t,ot⟩ := Lk.zf.ordered (a+b).n.val (a+b).d.val
      exact ⟨u,v,t,(Lk.below a oa).2 ax,(Lk.below b ob).2 by',
        (Lk.sum a b oa ob).2 ot,(Lk.lt q (a+b) op ot).2 lt⟩
  · rintro ⟨_,ad⟩ p
    constructor
    · intro pr
      obtain ⟨q,op⟩ := Lk.present (cr.1 p pr)
      rcases (ad q).1 ((Lk.below q op).1 pr) with h|h|⟨a,b,ax,by',lt⟩
      · exact .inl ((Lk.below q op).2 h)
      · exact .inr (.inl ((Lk.below q op).2 h))
      obtain ⟨u,oa⟩ := Lk.zf.ordered a.n.val a.d.val
      obtain ⟨v,ob⟩ := Lk.zf.ordered b.n.val b.d.val
      obtain ⟨t,ot⟩ := Lk.zf.ordered (a+b).n.val (a+b).d.val
      exact .inr (.inr ⟨u,v,t,(Lk.below a oa).2 ax,(Lk.below b ob).2 by',
        (Lk.sum a b oa ob).2 ot,(Lk.lt q (a+b) op ot).2 lt⟩)
    · rintro (px|py|⟨u,v,t,ux,vy,s,lt⟩)
      · obtain ⟨q,op⟩ := Lk.present (cx.1 p px)
        exact (Lk.below q op).2 ((ad q).2 (.inl ((Lk.below q op).1 px)))
      · obtain ⟨q,op⟩ := Lk.present (cy.1 p py)
        exact (Lk.below q op).2 ((ad q).2 (.inr (.inl ((Lk.below q op).1 py))))
      · obtain ⟨a,oa⟩ := Lk.present (cx.1 u ux)
        obtain ⟨b,ob⟩ := Lk.present (cy.1 v vy)
        obtain ⟨q,op⟩ := Lk.present (p := p) (by obtain ⟨i,j,_,_,_,_,h,_⟩ := lt; exact ⟨i,j,h⟩)
        exact (Lk.below q op).2 ((ad q).2 (.inr (.inr ⟨a,b,(Lk.below a oa).1 ux,(Lk.below b ob).1 vy,
          (Lk.lt q (a+b) op ((Lk.sum a b oa ob).1 s)).1 lt⟩)))

theorem unit (cr : FiniteReal w r) : UnitMass w r ↔ IU842.one z w r := by
  constructor
  · intro un
    refine ⟨Lk.real.mp cr,?_⟩
    intro i j ij
    constructor
    · rintro ⟨p,h,op⟩
      obtain ⟨a,b,⟨_,_,_,o⟩,ab⟩ := (un p).1 h
      obtain ⟨rfl,rfl⟩ := o.inj op
      exact ab
    · intro h
      obtain ⟨p,op⟩ := Lk.zf.ordered i j
      exact ⟨p,(un p).2 ⟨i,j,⟨ij.1,ij.2.1,Lk.nonempty.mpr ij.2.2,op⟩,h⟩,op⟩
  · intro un p
    constructor
    · intro h
      obtain ⟨q,op⟩ := Lk.present (cr.1 p h)
      exact ⟨_,_,Lk.rat q op,(un.2 _ _ q.ratOf).1 ⟨p,h,op⟩⟩
    · rintro ⟨a,b,⟨aw,bw,bn,op⟩,ab⟩
      obtain ⟨t,h,o⟩ := (un.2 _ _ ⟨aw,bw,Lk.nonempty.mp bn⟩).2 ab
      exact Lk.zf.ordered_unique o op ▸ h

end Bridge

end IU844
