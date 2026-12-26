import ICFraction

namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

noncomputable section
variable {h : ZF z w} {p q r : Q h}
def Q.below (q : Q h) (x : V) := G x q.n.val q.d.val

end
namespace ZF
noncomputable section
variable (h : ZF z w)
include h

theorem bound (cx : cut z w x) : ∃ q : Q h, ¬q.below x := by
  obtain ⟨a,b,p,n⟩ := cx.2.1
  exact ⟨Q.ofRat h p,n⟩

theorem upQ (cx : cut z w x) {p : Q h} (px : p.below x) :
    ∃ q : Q h, q.below x ∧ p < q := by
  obtain ⟨a,b,ab,lt⟩ := (h.cut_iff_rounded.mp cx).2.2.2 _ _ px
  let q := Q.ofRat h (a := a) (b := b) (cx.1.typed ab)
  exact ⟨q,ab,(NN.ratio (i := p.n) (j := p.d) (k := q.n) (l := q.d)).mp lt⟩

theorem downQ (cx : cut z w x) {p q : Q h} (qx : q.below x) (pq : p < q) :
    p.below x :=
  (h.cut_iff_rounded.mp cx).2.2.1 _ _ _ _ p.ratOf qx
    ((NN.ratio (i := p.n) (j := p.d) (k := q.n) (l := q.d)).mpr pq)

theorem lowerQ (cx : cut z w x) {p q : Q h} (qx : q.below x) (pq : p ≤ q) :
    p.below x := by
  obtain ⟨r,rx,qr⟩ := h.upQ cx qx
  exact h.downQ cx rx (lt_of_le_of_lt pq qr)

theorem compareCuts (cx : cut z w x) (cy : cut z w y)
    (f : ∀ p : Q h, p.below x → p.below y) : sub x y := by
  intro a ax
  obtain ⟨i,j,ni,nj,o⟩ := cx.1 a ax
  obtain ⟨b,by',o'⟩ := f (Q.ofRat h (a := i) (b := j) ⟨ni,nj⟩) ⟨a,ax,o⟩
  have : op i j b := o'
  have _ := cy.1 b by'
  exact h.opSingle this o ▸ by'

theorem totalCuts (cx : cut z w x) (cy : cut z w y) : sub x y ∨ sub y x := by
  by_cases ex : ∃ q : Q h, q.below x ∧ ¬q.below y
  · obtain ⟨q,qx,nqy⟩ := ex
    right
    apply h.compareCuts cy cx
    intro p py
    rcases Q.compareOr p q with pq|qp
    · exact h.downQ cx qx pq
    · exact (nqy (h.lowerQ cy py qp)).elim
  · exact .inl (h.compareCuts cx cy (fun p px => by by_contra no; exact ex ⟨p,px,no⟩))

theorem makeCut (P : V → V → Prop) (dP : D₂ P)
    (T : Q h → Prop) (eq : ∀ p : Q h, P p.n.val p.d.val ↔ T p)
    (bound : ∃ p, ¬T p) (lower : ∀ p q, T q → p < q → T p)
    (round : ∀ p, T p → ∃ q, T q ∧ p < q) :
    ∃ r, cut z w r ∧ ∀ p : Q h, p.below r ↔ T p := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨r,rr,spec⟩ := h.relSet w w (fun a b => b ≠ z ∧ P a b) (by
    unfold D₂
    apply D.and
    · fm
    · exact dP)
  have e' (p : Q h) : p.below r ↔ T p :=
    (spec _ _).trans ⟨fun v => (eq p).mp v.2.2.2,
      fun v => ⟨p.n.nat,p.d.nat,p.ratOf.2.2,(eq p).mpr v⟩⟩
  have typed {a b : V} (ab : G r a b) : rat z w a b := by
    obtain ⟨na,nb,nz,_⟩ := (spec _ _).mp ab
    exact ⟨na,nb,nz⟩
  refine ⟨r,h.cut_iff_rounded.mpr ⟨?_,?_,?_,?_⟩,e'⟩
  · intro t tr
    obtain ⟨i,j,ni,nj,o⟩ := rr _ tr
    exact ⟨i,j,ni,⟨nj,(typed (a := i) (b := j) ⟨t,tr,o⟩).2.2⟩,o⟩
  · obtain ⟨p,np⟩ := bound
    exact ⟨_,_,p.ratOf,fun v => np ((e' p).mp v)⟩
  · intro a b c d ab cd lt
    let p := Q.ofRat h ab
    let q := Q.ofRat h (typed cd)
    exact (e' p).mpr (lower p q ((e' q).mp cd)
      ((NN.ratio (i := p.n) (j := p.d) (k := q.n) (l := q.d)).mp lt))
  · intro a b ab
    let p := Q.ofRat h (typed ab)
    obtain ⟨q,tq,pq⟩ := round p ((e' p).mp ab)
    exact ⟨_,_,(e' q).mpr tq,(NN.ratio (i := p.n) (j := p.d) (k := q.n) (l := q.d)).mpr pq⟩

theorem rationalCut (q : Q h) :
    ∃ r, cut z w r ∧ ∀ p : Q h, p.below r ↔ p < q := by
  have : Nonempty V := ⟨z⟩
  exact h.makeCut (fun a b => ratioLt w a b q.n.val q.d.val) (by fm) (· < q)
    (fun p => NN.ratio (i := p.n) (j := p.d) (k := q.n) (l := q.d))
    ⟨q,lt_irrefl _⟩ (fun _ _ a b => lt_trans b a)
    (fun _ pq => by obtain ⟨r,pr,rq⟩ := Q.interpolate pq; exact ⟨r,rq,pr⟩)

theorem oneExists : ∃ u, one z w u := by
  obtain ⟨u,cu,pu⟩ := h.rationalCut 1
  refine ⟨u,cu,fun a b ab => ?_⟩
  exact (pu (Q.ofRat h ab)).trans (Q.ltOne _)

end
end ZF
end IU842
