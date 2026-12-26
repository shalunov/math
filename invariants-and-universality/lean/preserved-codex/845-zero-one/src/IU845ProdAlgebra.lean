import IU845CutProduct
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}
variable {i j k l m n f g p q u v t r s A B C D' H F R J K X T U Y : V}
noncomputable section
set_option maxRecDepth 7500
set_option maxHeartbeats 5000000
variable {h : ZF z w}

def times845 (z w x y t : V) := cut z w t ∧ ∀ i j, rat z w i j →
    (G t i j ↔ priced845 w x y i j)

namespace Mass
variable {u v a b : Mass h}

theorem timesIff (x y : Mass h) : times845 z w x.val y.val t ↔ t = (x*y).val := by
  have eq (i j : V) (r : rat z w i j) : G (x*y).val i j ↔ priced845 w x.val y.val i j :=
    (readProd x y (Q.ofRat h r)).trans (price x y (Q.ofRat h r)).symm
  exact ⟨fun ht => h.cutExt ht.1 (x*y).ok fun i j r => (ht.2 i j r).trans (eq i j r).symm,
    by rintro rfl; exact ⟨(x*y).ok,eq⟩⟩

theorem prodComm (x y : Mass h) : x*y = y*x := by
  apply ext
  apply h.cutExt (x*y).ok (y*x).ok
  intro i j r
  let p := Q.ofRat h r
  refine (readProd x y p).trans (Iff.trans ?_ (readProd y x p).symm)
  constructor <;> rintro ⟨s,t,a,b,l⟩ <;> exact ⟨t,s,b,a,by rw [Q.swapMul];exact l⟩

theorem prodZero (x : Mass h) : x*0 = 0 := by
  apply le_antisymm _ (nn _)
  apply h.compareCuts (x*0).ok h.zeroCut
  intro p e
  obtain ⟨_,_,_,bad,_⟩ := (readProd _ _ _).mp e
  exact (h.noEmptyEntry _ _ bad).elim

theorem prodOne (x : Mass h) : x*1 = x := by
  apply le_antisymm
  · apply h.compareCuts (x*1).ok x.ok
    intro p e
    obtain ⟨a,b,ax,b1,lt⟩ := (readProd _ _ _).mp e
    have b' := Q.ltOne b |>.mpr (isOne.2 _ _ b.ratOf |>.mp b1)
    have ha : a*(1 : Q h) ≤ a := by
      change a.n*1*a.d ≤ a.n*(a.d*1)
      simp only [mul_one,le_refl]
    exact h.downQ x.ok ax (lt_of_lt_of_le lt ((Q.pmul (le_refl a) b'.le).trans ha))
  · apply h.compareCuts x.ok (x*1).ok
    intro p e
    obtain ⟨a,ax,l⟩ := h.upQ x.ok e
    obtain ⟨b,b1,pb⟩ := Q.lowerFactor l
    exact (readProd _ _ _).mpr ⟨a,b,ax,(isOne.2 _ _ b.ratOf).mpr ((Q.ltOne _).mp b1),pb⟩

theorem prodLe (ua : u ≤ a) (vb : v ≤ b) : u*v ≤ a*b := by
  apply h.compareCuts (u*v).ok (a*b).ok
  intro p e
  obtain ⟨x,y,xu,yv,l⟩ := (readProd _ _ _).mp e
  exact (readProd _ _ _).mpr ⟨x,y,G.liftSub ua xu,G.liftSub vb yv,l⟩

theorem prodSplit {p : Q h} (e : permits (u*v).val p) :
    ∃ a b : Q h, permits u.val a ∧ permits v.val b ∧ p ≤ a*b := by
  rcases e with z|lt
  · exact ⟨0,0,.inl rfl,.inl rfl,(Q.leZero z).trans (Q.nonneg _)⟩
  obtain ⟨a,b,au,bv,l⟩ := (readProd _ _ _).mp lt
  exact ⟨a,b,.inr au,.inr bv,l.le⟩

theorem belowPerm {p q : Q h} (a : permits u.val q) (l : p < q) : p.below u.val := by
  rcases a with z|qu
  · exact (l.not_ge ((Q.leZero z).trans (Q.nonneg _))).elim
  exact h.downQ u.ok qu l

theorem prodAdd (x y r : Mass h) : (x+y)*r = x*r+y*r := by
  apply le_antisymm
  · apply h.compareCuts ((x+y)*r).ok (x*r+y*r).ok
    intro p e
    obtain ⟨a,b,axy,br,l⟩ := (readProd _ _ _).mp e
    obtain ⟨s,t,sx,ty,le⟩ := h.budgetSplit x.ok y.ok (sum _ _) a axy
    exact h.budgetBound (x*r).ok (y*r).ok (sum _ _) (prodPermits sx (.inr br))
      (prodPermits ty (.inr br))
      (lt_of_lt_of_le l ((Q.pmul le.le (le_refl b)).trans (Q.distL _ _ _).1))
  · apply h.compareCuts (x*r+y*r).ok ((x+y)*r).ok
    intro p e
    obtain ⟨i,j,ix,jy,l⟩ := h.budgetSplit (x*r).ok (y*r).ok (sum _ _) p e
    obtain ⟨s,u,sx,ur,il⟩ := prodSplit (u := x) (v := r) ix
    obtain ⟨t,v,ty,vr,jl⟩ := prodSplit (u := y) (v := r) jy
    obtain ⟨d,dr,ud,vd⟩ : ∃ d, permits r.val d ∧ u ≤ d ∧ v ≤ d := by
      rcases Q.compareOr u v with uv|vu
      · exact ⟨v,vr,uv.le,le_rfl⟩
      exact ⟨u,ur,le_rfl,vu⟩
    apply belowPerm (prodPermits (u := x+y) (v := r) (h.combine x.ok y.ok (sum _ _) sx ty) dr)
    exact lt_of_lt_of_le l ((Q.plusLe (il.trans (Q.pmul (le_refl s) ud))
      (jl.trans (Q.pmul (le_refl t) vd))).trans (Q.distL _ _ _).2)

theorem prodRight (x y r : Mass h) : r*(x+y) = r*x + r*y := by
  rw [prodComm r,prodAdd,prodComm x,prodComm y]

theorem prodPositive (hx : u ≠ 0) (hy : v ≠ 0) : u*v ≠ 0 := by
  have pos (r : Mass h) (n : r ≠ 0) : ∃ p : Q h, p.below r.val ∧ 0 < p := by
    obtain ⟨p,hp,t⟩ := gap (lt_of_le_of_ne (nn r) (Ne.symm n))
    rw [zero_add] at t
    obtain ⟨q,hq,l⟩ := Q.interpolate hp
    exact ⟨q,(read_lt _ _).mpr ((realLt l).trans_le t),hq⟩
  obtain ⟨p,pu,pp⟩ := pos u hx
  obtain ⟨q,qv,pq⟩ := pos v hy
  have l : 0 < p*q := (Q.positive _).mpr (mul_pos ((Q.positive _).mp pp) ((Q.positive _).mp pq))
  have e := (readProd u v _).mpr ⟨p,q,pu,qv,l⟩
  intro eq
  rw [eq] at e
  exact h.noEmptyEntry _ _ e
end Mass
end
end IU842
