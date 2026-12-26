import IU845Grid
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {b : Base M}
open Localization
noncomputable section
variable {A B C X Y T o m : M} {x y z : Fr b}

theorem Good.mon (s : Sub A B) (e : Has A x) : Has B x := by
  obtain ⟨p,h,t⟩ := e
  exact ⟨p,s p h,t⟩

theorem Good.eq (ha : Good b A) (hb : Good b B)
    (e : ∀ x : Fr b, Has A x ↔ Has B x) : A = B := by
  apply b.Z.ext
  intro p
  by_cases h : Frac b.w p
  · obtain ⟨x,c⟩ := codeFrac b h
    exact (ha.iff c).trans ((e x).trans (hb.iff c).symm)
  exact iff_of_false (fun pa => h (ha.1 p pa)) (fun pb => h (hb.1 p pb))

theorem Good.sub (ha : Good b A) (hb : Good b B)
    (e : ∀ x : Fr b, Has A x → Has B x) : Sub A B := by
  intro p pa
  obtain ⟨x,c⟩ := codeFrac b (ha.1 p pa)
  exact (hb.iff c).mpr (e x ⟨p,pa,c⟩)

def SumAt (b : Base M) (A B C : M) := ∀ z : Fr b, Has C z ↔
  ∃ x y : Fr b, Has A x ∧ Has B y ∧ z < x+y

theorem CutSum.sumAt (s : CutSum b.w A B C) (ha : Good b A) (hb : Good b B)
    (na : ¬ EmptySet A) (nb : ¬ EmptySet B) : SumAt b A B C := by
  rcases s with ⟨n,_⟩|⟨n,_⟩|⟨_,_,_,_,_,bound,cut⟩
  · exact (na n).elim
  · exact (nb n).elim
  intro z
  constructor
  · rintro ⟨p,pc,h⟩
    obtain ⟨_,q,r,i,j,qa,rb,sm,below⟩ := (cut p).mp pc
    obtain ⟨x,cx⟩ := codeFrac b (ha.1 _ qa)
    obtain ⟨y,cy⟩ := codeFrac b (hb.1 _ rb)
    obtain ⟨a,d,_,e,u⟩ := cx.sum cy
    obtain ⟨rfl,rfl⟩ := u i j sm
    exact ⟨x,y,⟨q,qa,cx⟩,⟨r,rb,cy⟩,e.symm ▸ (h.below a d).mp below⟩
  · rintro ⟨x,y,⟨q,qa,cx⟩,⟨r,rb,cy⟩,l⟩
    obtain ⟨a,d,t,e,_⟩ := cx.sum cy
    have lt := (Fr.toOne a d).mpr (bound q r qa rb _ _ t)
    rw [e] at l
    obtain ⟨p,h⟩ := codeEx z
    exact ⟨p,(cut p).mpr ⟨h.frac.mpr (l.trans lt),q,r,_,_,qa,rb,t,(h.below a d).mpr l⟩,h⟩

theorem SumAt.combine (s : SumAt b A B C) (ha : Good b A)
    (h : Has A x) (g : Has B y) : Has C (x+y) := by
  obtain ⟨u,e,l⟩ := ha.round h
  exact (s _).mpr ⟨u,y,e,g,add_lt_add_left l y⟩

theorem SumAt.cut (s : SumAt b A B C) (ha : Good b A) (hb : Good b B)
    (hc : Good b C) (na : ¬ EmptySet A) (nb : ¬ EmptySet B) : CutSum b.w A B C := by
  obtain ⟨x,xa,_⟩ := ha.some na
  obtain ⟨y,yb,_⟩ := hb.some nb
  have nc : ¬ EmptySet C := by
    obtain ⟨_,h,_⟩ := s.combine ha xa yb
    exact fun n => n _ h
  refine .inr (.inr ⟨na,nb,nc,ha.sub hc ?_,hb.sub hc ?_,?_,?_⟩)
  · exact fun v h => hc.down (s.combine ha h yb) (le_add_of_nonneg_right (Fr.nn y))
  · exact fun v h => hc.down (s.combine ha xa h) (le_add_of_nonneg_left (Fr.nn x))
  · intro p q pa qb i j sf
    obtain ⟨u,h⟩ := codeFrac b (ha.1 _ pa)
    obtain ⟨v,g⟩ := codeFrac b (hb.1 _ qb)
    obtain ⟨a,d,_,e,m⟩ := h.sum g
    obtain ⟨rfl,rfl⟩ := m i j sf
    have lt := hc.lt (s.combine ha (x := u) (y := v) ⟨p,pa,h⟩ ⟨q,qb,g⟩)
    rw [e] at lt
    exact (Fr.toOne a d).mp lt
  · intro p
    constructor
    · intro pc
      obtain ⟨z,t⟩ := codeFrac b (hc.1 _ pc)
      obtain ⟨u,v,⟨q,qa,h⟩,⟨r,rb,g⟩,l⟩ := (s z).mp ⟨p,pc,t⟩
      obtain ⟨a,d,sf,e,_⟩ := h.sum g
      rw [e] at l
      exact ⟨hc.1 _ pc,q,r,_,_,qa,rb,sf,(t.below a d).mpr l⟩
    · rintro ⟨fp,q,r,i,j,qa,rb,sf,bl⟩
      obtain ⟨z,t⟩ := codeFrac b fp
      obtain ⟨u,h⟩ := codeFrac b (ha.1 _ qa)
      obtain ⟨v,g⟩ := codeFrac b (hb.1 _ rb)
      obtain ⟨a,d,_,e,un⟩ := h.sum g
      obtain ⟨rfl,rfl⟩ := un i j sf
      exact hc.mem t (s.combine ha (x := u) (y := v) ⟨q,qa,h⟩ ⟨r,rb,g⟩)
        (e.symm ▸ (t.below a d).mp bl)

theorem Scale.combine (hm : Good b m) (na : ¬ EmptySet m) (ha : Good b A)
    (hc : Good b C) (sub : Sub C m) (s : SumAt b A B C)
    (l : Scale m A x) (r : Scale m B y) : Scale m C (x+y) := by
  obtain ⟨a,xa,_,la⟩ := l
  obtain ⟨d,yd,_,ld⟩ := r
  have low : Lower m C (a+d) := by
    intro t tm
    rw [add_mul]
    exact s.combine ha (la t tm) (ld t tm)
  have le : a+d ≤ 1 := hm.noExpand na (fun t h => Good.mon sub (low t h))
  obtain ⟨u,v,w⟩ := Fr.mid (add_lt_add xa yd)
  refine ⟨u,v,lt_of_lt_of_le w le,?_⟩
  intro t tm
  exact hc.down (low t tm) (mul_le_mul_of_nonneg_right w.le (Fr.nn _))

theorem Scale.out (n : ¬ Scale m A x) (xy : x < y) (y1 : y < 1) :
    ∃ r : Fr b, Has m r ∧ ¬ Has A (y*r) := by
  by_contra bad
  exact n ⟨y,xy,y1,fun r rm => Classical.byContradiction fun h => bad ⟨r,rm,h⟩⟩

theorem Scale.split (ha : Good b A) (hb : Good b B)
    (hx : Good b X) (hy : Good b Y) (nx : ¬ EmptySet X) (ny : ¬ EmptySet Y)
    (ex : ∀ r : Fr b, Has X r ↔ Scale m A r) (ey : ∀ r : Fr b, Has Y r ↔ Scale m B r)
    (s : SumAt b A B C) (l : Scale m C z) :
    ∃ x y : Fr b, Has X x ∧ Has Y y ∧ z < x + y := by
  obtain ⟨v,zv,v1,low⟩ := l
  obtain ⟨j,zj,jv⟩ := Fr.mid zv
  obtain ⟨u,uj,ju⟩ := Fr.gap zj
  obtain ⟨d,dj,jd⟩ := Fr.gap jv
  have pos := lt_min uj dj
  obtain ⟨a,c,ax,nc,ca⟩ := hx.grid nx pos
  obtain ⟨f,g,fy,ng,gf⟩ := hy.grid ny pos
  refine ⟨a,f,ax,fy,lt_of_not_ge ?_⟩
  intro le
  obtain ⟨p,cp,pa⟩ := Fr.mid ca
  obtain ⟨q,gq,qf⟩ := Fr.mid gf
  have sum : p+q < v := by
    apply lt_of_lt_of_le (add_lt_add pa qf)
    rw [add_add_add_comm,← jd,← ju,add_assoc z u d]
    exact add_le_add le (add_le_add (min_le_left _ _) (min_le_right _ _))
  have lp := (le_add_of_nonneg_right (Fr.nn q)).trans_lt (sum.trans v1)
  have lq := (le_add_of_nonneg_left (Fr.nn p)).trans_lt (sum.trans v1)
  obtain ⟨r,rm,rp⟩ := Scale.out ((ex c).not.mp nc) cp lp
  obtain ⟨t,tm,tq⟩ := Scale.out ((ey g).not.mp ng) gq lq
  let k := max r t
  have km : Has m (max r t) := (le_total r t).elim
    (fun h => (max_eq_right h).symm ▸ tm) (fun h => (max_eq_left h).symm ▸ rm)
  obtain ⟨i,j',ia,jb,l'⟩ := (s _).mp (low k km)
  have ip : i ≤ p*k := le_of_not_gt fun h =>
    rp (ha.down ia (le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Fr.nn p)) h.le))
  have iq : j' ≤ q*k := le_of_not_gt fun h =>
    tq (hb.down jb (le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Fr.nn q)) h.le))
  apply l'.not_ge
  exact le_trans (add_le_add ip iq) (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right sum.le (Fr.nn _))

end
end IU845
