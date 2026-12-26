import ICBudget
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

namespace Q
variable {h : ZF z w}

theorem leZero {p : Q h} (hp : p.n = 0) : p ≤ 0 := by
  change p.n * 1 ≤ 0 * p.d
  rw [hp,zero_mul,zero_mul]

theorem flipSum (a b : Q h) : a+b ≤ b+a := by
  change (a.n*b.d+b.n*a.d)*(b.d*a.d) ≤ (b.n*a.d+a.n*b.d)*(a.d*b.d)
  exact le_of_eq (by ac_rfl)

theorem regroup (a b c : Q h) : a+b+c ≤ a+(b+c) ∧ a+(b+c) ≤ a+b+c := by
  have n : (a+b+c).n = (a+(b+c)).n := by
    change (a.n*b.d+b.n*a.d)*c.d+c.n*(a.d*b.d) =
      a.n*(b.d*c.d)+(b.n*c.d+c.n*b.d)*a.d
    rw [add_mul,add_mul]
    ac_rfl
  have d : (a+b+c).d = (a+(b+c)).d := mul_assoc _ _ _
  rw [compareLe,compareLe,n,d]
  exact ⟨le_rfl,le_rfl⟩

theorem increment {p q : Q h} (lt : p < q) : ∃ d : Q h, 0 < d ∧ p + d ≤ q := by
  obtain ⟨m,hm,i,j,_,_,hi,hj,_,_⟩ := simultaneous p q p q
  have ij : i < j := (mul_lt_mul_iff_left₀ hm).mp (show grid hm i < grid hm j from
    lt_of_le_of_lt hi.1 (lt_of_lt_of_le lt hj.2))
  obtain ⟨d,eq⟩ := NN.gap ij.le
  have pd : 0 < d := lt_of_le_of_ne (NN.nonneg d) (by
    intro e; rw [← e,add_zero] at eq; exact ij.ne eq)
  have le := (gridAdd hm i d).2
  rw [eq] at le
  exact ⟨grid hm d,(positive _).mpr pd,le_trans (plusLe hi.2 le_rfl) (le.trans hj.1)⟩
end Q

namespace ZF
variable (h : ZF z w) {s t r : V}
include h

theorem permitSplit (cx : cut z w x) (cy : cut z w y) (add : plus z w x y s)
    {p : Q h} (small : permits s p) : ∃ a b : Q h, pays x y p a b := by
  rcases small with v|v
  · exact ⟨0,0,.inl rfl,.inl rfl,(Q.leZero v).trans (Q.plusSelf 0 0)⟩
  · obtain ⟨a,b,ax,by',lt⟩ := h.budgetSplit cx cy add _ v
    exact ⟨a,b,ax,by',lt.le⟩

theorem combine (cx : cut z w x) (cy : cut z w y) (add : plus z w x y s)
    {p q : Q h} (px : permits x p) (qy : permits y q) : permits s (p+q) := by
  rcases px with v|v
  · exact h.permitLower add.1
      (show permits s q from qy.imp_right (G.liftSub (h.addIncl add cx cy).2))
      ((Q.plusLe (Q.leZero v) le_rfl).trans (Q.zeroCancel q).2)
  rcases qy with u|u
  · exact h.permitLower add.1
      (show permits s p from .inr (G.liftSub (h.addIncl add cx cy).1 v))
      ((Q.plusLe le_rfl (Q.leZero u)).trans (Q.cancelZero p).2)
  obtain ⟨r,rx,pr⟩ := h.upQ cx v
  exact .inr ((((h.plus_iff_rational cx cy).mp add).2 _).mpr
    (.inr (.inr ⟨r,q,rx,u,Q.plusLt pr le_rfl⟩)))

theorem budgetBound (cx : cut z w x) (cy : cut z w y) (add : plus z w x y s)
    {p q r : Q h} (px : permits x p) (qy : permits y q) (lt : r < p + q) :
    r.below s := by
  rcases h.combine cx cy add px qy with no|v
  · exact (lt.not_ge ((Q.leZero no).trans (Q.nonneg _))).elim
  · exact h.downQ add.1 v lt

theorem cashComm (cx : cut z w x) (cy : cut z w y) (add : plus z w x y s) :
    plus z w y x s := by
  refine (h.plus_iff_rational cy cx).mpr ⟨add.1,?_⟩
  intro t
  rw [((h.plus_iff_rational cx cy).mp add).2]
  constructor
  · rintro (tx|ty|⟨p,q,px,qy,lt⟩)
    · exact .inr (.inl tx)
    · exact .inl ty
    · exact .inr (.inr ⟨q,p,qy,px,lt_of_lt_of_le lt (Q.flipSum _ _)⟩)
  · rintro (ty|tx|⟨q,p,qy,px,lt⟩)
    · exact .inr (.inl ty)
    · exact .inl tx
    · exact .inr (.inr ⟨p,q,px,qy,lt_of_lt_of_le lt (Q.flipSum _ _)⟩)

theorem cashAssoc (ca : cut z w a) (cb : cut z w b) (cc : cut z w c)
    (ab : plus z w a b x) (bc : plus z w b c y) (xc : plus z w x c r)
    (ay : plus z w a y s) : r = s := by
  apply h.antisymm
  · apply h.compareCuts xc.1 ay.1
    intro p pr
    obtain ⟨u,v,ux,vc,lt⟩ := h.budgetSplit ab.1 cc xc p pr
    obtain ⟨i,j,ia,jb,le⟩ := h.permitSplit ca cb ab ux
    exact h.budgetBound ca bc.1 ay ia (h.combine cb cc bc jb vc)
      (lt_of_lt_of_le lt ((Q.plusLe le le_rfl).trans (Q.regroup _ _ _).1))
  · apply h.compareCuts ay.1 xc.1
    intro p ps
    obtain ⟨u,v,ua,vy,lt⟩ := h.budgetSplit ca bc.1 ay p ps
    obtain ⟨i,j,ib,jc,le⟩ := h.permitSplit cb cc bc vy
    exact h.budgetBound ab.1 cc xc (h.combine ca cb ab ua ib) jc
      (lt_of_lt_of_le lt ((Q.plusLe le_rfl le).trans (Q.regroup _ _ _).2))

theorem cashGap (cx : cut z w x) (cy : cut z w y) (no : ¬sub y x) :
    ∃ a b, cut z w a ∧ a ≠ z ∧ plus z w x a b ∧ sub b y := by
  have ex : ∃ p : Q h, p.below y ∧ ¬p.below x := by
    by_contra bad
    exact no (h.compareCuts cy cx (fun p py => by by_contra px; exact bad ⟨p,py,px⟩))
  obtain ⟨p,py,npx⟩ := ex
  obtain ⟨q,qy,pq⟩ := h.upQ cy py
  obtain ⟨d,pd,le⟩ := Q.increment pq
  obtain ⟨a,ca,ad⟩ := h.rationalCut d
  obtain ⟨b,ab,_⟩ := h.plusExists cx ca
  have az : a ≠ z := by
    intro ez
    have u := (ad 0).mpr pd
    rw [ez] at u
    exact h.noEmptyEntry _ _ u
  refine ⟨a,b,ca,az,ab,h.compareCuts ab.1 cy ?_⟩
  intro t tb
  obtain ⟨i,j,ix,ja,lt⟩ := h.budgetSplit cx ca ab _ tb
  have ip : i ≤ p := ix.elim (fun u => (Q.leZero u).trans (Q.nonneg p))
    (fun u => Q.le_of_not_lt (fun v => npx (h.downQ cx u v)))
  have jd : j ≤ d := ja.elim (fun u => (Q.leZero u).trans (Q.nonneg d))
    (fun u => ((ad _).mp u).le)
  exact h.downQ cy qy (lt_of_lt_of_le lt ((Q.plusLe ip jd).trans le))

theorem cashCancel (ca : cut z w a) (cb : cut z w b) (cc : cut z w c)
    (ac : plus z w a c x) (bc : plus z w b c y) (xy : sub x y) : sub a b := by
  by_contra bad
  obtain ⟨u,v,cu,ne,bu,va⟩ := h.cashGap cb ca bad
  obtain ⟨r,ru,_⟩ := h.plusExists bc.1 cu
  obtain ⟨s,vs,_⟩ := h.plusExists bu.1 cc
  have eq := h.cashAssoc cc cb cu (h.cashComm cb cc bc) bu
    ru (h.cashComm bu.1 cc vs)
  have ry := (h.cutMonotone bu.1 cc ca cc vs ac va (.refl c)).trans xy
  have ey := h.antisymm (eq.symm ▸ ry) (h.addIncl ru bc.1 cu).1
  exact ne (h.noAbsorption cu (ey ▸ ru))
end ZF
end IU842
