import IU844Convert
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

theorem below (q : IU842.Q Lk.donor) (op : Ordered q.n.val q.d.val p) :
    p ∈ᵐ x ↔ q.below x := by
  refine ⟨fun h => ⟨p,h,op⟩,?_⟩
  rintro ⟨u,h,o⟩
  exact Lk.zf.ordered_unique o op ▸ h

theorem lt (q r : IU842.Q Lk.donor) (op : Ordered q.n.val q.d.val p)
    (ot : Ordered r.n.val r.d.val t) : FLt w p t ↔ q < r := by
  constructor
  · rintro ⟨a,b,c,d,u,v,⟨_,_,_,o⟩,⟨_,_,_,o'⟩,uw,vw,m,k,l⟩
    obtain ⟨rfl,rfl⟩ := op.inj o
    obtain ⟨rfl,rfl⟩ := ot.inj o'
    obtain rfl := m.unique (Lk.mul q.n r.d) Lk.zf Lk.hw uw (q.n*r.d).nat
    obtain rfl := k.unique (Lk.mul r.n q.d) Lk.zf Lk.hw vw (r.n*q.d).nat
    exact l
  · exact fun h => ⟨_,_,_,_,_,_,Lk.rat q op,Lk.rat r ot,(q.n*r.d).nat,
      (r.n*q.d).nat,Lk.mul q.n r.d,Lk.mul r.n q.d,h⟩

theorem real : FiniteReal w x ↔ IU842.cut z w x := by
  constructor
  · rintro ⟨typ,⟨p,rp,nx⟩,cl⟩
    obtain ⟨q,oq⟩ := Lk.present rp
    refine ⟨?_,⟨_,_,q.ratOf,fun hx => nx ((Lk.below q oq).2 hx)⟩,?_⟩
    · intro s sx
      obtain ⟨a,b,aw,bw,bn,op⟩ := typ s sx
      exact ⟨a,b,aw,⟨bw,Lk.nonempty.mp bn⟩,op⟩
    · intro a b ab
      let u := IU842.Q.ofRat Lk.donor ab
      obtain ⟨t,ot⟩ := Lk.zf.ordered a b
      change u.below x ↔ _
      rw [← Lk.below u ot,cl]
      constructor
      · rintro ⟨v,vx,lt⟩
        obtain ⟨r,h⟩ := Lk.present (typ v vx)
        exact ⟨_,_,(Lk.below r h).1 vx,(Lk.donor.cross ab.1 ab.2.1 r.n.nat r.d.nat).2
          ((IU842.NN.ratio (h := Lk.donor) (i := u.n) (j := u.d) (k := r.n) (l := r.d)).2
            ((Lk.lt u r ot h).1 lt))⟩
      · rintro ⟨c,d,cd,lt⟩
        obtain ⟨v,hv,op⟩ := cd
        obtain ⟨r,h⟩ := Lk.present (typ v hv)
        obtain ⟨rfl,rfl⟩ := h.inj (show Ordered c d v from op)
        refine ⟨v,hv,(Lk.lt u r ot h).2 ?_⟩
        exact (IU842.NN.ratio (h := Lk.donor) (i := u.n) (j := u.d) (k := r.n) (l := r.d)).1
          ((Lk.donor.cross ab.1 ab.2.1 r.n.nat r.d.nat).1 lt)
  · intro c
    obtain ⟨rel,⟨a,b,ab,ng⟩,lower,round⟩ := Lk.donor.cut_iff_rounded.mp c
    obtain ⟨p,op⟩ := Lk.zf.ordered a b
    have typ : ∀ t, t ∈ᵐ x → Rational w t := by
      intro t tx
      obtain ⟨i,j,iw,⟨jw,nj⟩,o⟩ := rel t tx
      exact ⟨i,j,iw,jw,Lk.nonempty.2 nj,o⟩
    refine ⟨typ,⟨p,⟨a,b,ab.1,ab.2.1,Lk.nonempty.2 ab.2.2,op⟩,fun px => ng ⟨p,px,op⟩⟩,?_⟩
    intro t
    constructor
    · intro tx
      obtain ⟨u,ou⟩ := Lk.present (typ t tx)
      obtain ⟨r,hr,lt⟩ := Lk.donor.upQ c ((Lk.below u ou).1 tx)
      obtain ⟨v,ov⟩ := Lk.zf.ordered r.n.val r.d.val
      exact ⟨v,(Lk.below r ov).2 hr,(Lk.lt u r ou ov).2 lt⟩
    · rintro ⟨v,vx,lt⟩
      obtain ⟨r,ov⟩ := Lk.present (typ v vx)
      obtain ⟨u,ou⟩ := Lk.present (p := t) (by obtain ⟨a,b,_,_,_,_,h,_⟩ := lt; exact ⟨a,b,h⟩)
      exact (Lk.below u ou).2 (Lk.donor.downQ c ((Lk.below r ov).1 vx) ((Lk.lt u r ou ov).1 lt))

end Bridge

end IU844
