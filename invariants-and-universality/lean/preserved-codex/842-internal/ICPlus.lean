import ICCut

namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {r s : V}
def addRaw (z w x y a b : V) :=
  G x a b ∨ G y a b ∨ ∃ i j m, G x i m ∧ G y j m ∧ sumBound z w a b i j m

def addQ {z w : V} {h : ZF z w} (x y : V) (p : Q h) :=
  p.below x ∨ p.below y ∨ ∃ a b : Q h, a.below x ∧ b.below y ∧ p < a+b

namespace ZF
variable (h : ZF z w)
include h

theorem raw_iff_addQ (cx : cut z w x) (cy : cut z w y) (p : Q h) :
    addRaw z w x y p.n.val p.d.val ↔ addQ x y p := by
  apply or_congr_right
  apply or_congr_right
  constructor
  · rintro ⟨i,j,m,im,jm,sm⟩
    obtain ⟨ni,nm,nz⟩ := cx.1.typed im
    let a : NN h := ⟨i,ni⟩
    let b : NN h := ⟨j,(cy.1.typed jm).1⟩
    let d : NN h := ⟨m,nm⟩
    have hd : 0 < d := (h.zeroLe nm).resolve_right nz
    exact ⟨⟨a,d,hd⟩,⟨b,d,hd⟩,im,jm,(Q.cancelDen hd a b p).mpr
      ((NN.budget (i := p.n) (j := p.d) (k := a) (l := b) (m := d)).mp sm)⟩
  · rintro ⟨a,b,ax,by',lt⟩
    obtain ⟨i,j,m,hm,ia,jb,le⟩ := Q.common a b
    exact ⟨i.val,j.val,m.val,h.lowerQ cx ax ia,h.lowerQ cy by' jb,
      (NN.budget (i := p.n) (j := p.d) (k := i) (l := j) (m := m)).mpr
        ((Q.cancelDen hm i j p).mp (lt_of_lt_of_le lt le))⟩

theorem plus_iff_rational (cx : cut z w x) (cy : cut z w y) :
    plus z w x y r ↔ cut z w r ∧ ∀ p : Q h, p.below r ↔ addQ x y p := by
  rw [h.plus_iff_cutSum cx cy]
  constructor
  · rintro ⟨cr,ad⟩
    exact ⟨h.cut_iff_rounded.mpr cr,fun p => (ad _ _ p.ratOf).trans (h.raw_iff_addQ cx cy p)⟩
  · rintro ⟨cr,ad⟩
    refine ⟨h.cut_iff_rounded.mp cr,?_⟩
    intro i j ij
    let p := Q.ofRat h ij
    exact (ad p).trans (h.raw_iff_addQ cx cy p).symm

theorem plusExists (cx : cut z w x) (cy : cut z w y) : ∃! r, plus z w x y r := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨a,ax⟩ := h.bound cx
  obtain ⟨b,by'⟩ := h.bound cy
  obtain ⟨r,cr,pr⟩ := h.makeCut (addRaw z w x y) (by fm) (addQ x y)
    (h.raw_iff_addQ cx cy) (by
      refine ⟨a+b,?_⟩
      rintro (v|v|⟨p,q,px,qy,lt⟩)
      · exact ax (h.lowerQ cx v (a.plusSelf b))
      · exact by' (h.lowerQ cy v (a.selfPlus b))
      · have pa : p ≤ a := Q.le_of_not_lt (fun t => ax (h.downQ cx px t))
        have qb : q ≤ b := Q.le_of_not_lt (fun t => by' (h.downQ cy qy t))
        exact lt.not_ge (Q.plusLe pa qb)) (by
      rintro p q (v|v|⟨i,j,ix,jy,lt⟩) pq
      · exact .inl (h.downQ cx v pq)
      · exact .inr (.inl (h.downQ cy v pq))
      · exact .inr (.inr ⟨i,j,ix,jy,lt_trans pq lt⟩)) (by
      rintro p (v|v|⟨i,j,ix,jy,lt⟩)
      · obtain ⟨q,qx,pq⟩ := h.upQ cx v
        exact ⟨q,.inl qx,pq⟩
      · obtain ⟨q,qy,pq⟩ := h.upQ cy v
        exact ⟨q,.inr (.inl qy),pq⟩
      · obtain ⟨q,pq,qt⟩ := Q.interpolate lt
        exact ⟨q,.inr (.inr ⟨i,j,ix,jy,qt⟩),pq⟩)
  have sum := (h.plus_iff_rational cx cy).mpr ⟨cr,pr⟩
  exact ⟨r,sum,fun _ t => h.plusUnique t sum⟩

theorem cutMonotone (cx : cut z w x) (cy : cut z w y)
    (ca : cut z w a) (cb : cut z w b) (p : plus z w x y r) (q : plus z w a b s)
    (xa : sub x a) (yb : sub y b) : sub r s := by
  apply h.compareCuts p.1 q.1
  intro t tr
  apply (((h.plus_iff_rational ca cb).mp q).2 t).mpr
  rcases (((h.plus_iff_rational cx cy).mp p).2 t).mp tr with tx|ty|⟨u,v,ux,vy,lt⟩
  · exact .inl (G.liftSub xa tx)
  · exact .inr (.inl (G.liftSub yb ty))
  · exact .inr (.inr ⟨u,v,G.liftSub xa ux,G.liftSub yb vy,lt⟩)

end ZF
end IU842
