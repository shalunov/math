import ICGrid
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

section
variable {h : ZF z w}
def permits (x : V) (q : Q h) := q.n = 0 ∨ q.below x
def pays (x y : V) (r a b : Q h) := permits x a ∧ permits y b ∧ r ≤ a + b
def sideLeft (x y : V) (r : Q h) (F : Q h → Q h → Prop) (u : Q h) :=
  u.n = 0 ∨ ∃ a b, pays x y r a b ∧ F a b ∧ (a+u).below x
def sideRight (x y : V) (r : Q h) (F : Q h → Q h → Prop) (u : Q h) :=
  u.n = 0 ∨ ∃ a b, pays x y r a b ∧ ¬ F a b ∧ (b+u).below y

namespace Q
variable {m i j k l : NN h}
def grid (hm : 0 < m) (i : NN h) : Q h := ⟨i,m,hm⟩

theorem gridLe (hm : 0 < m) (i j : NN h) :
    grid hm i ≤ grid hm j ↔ i ≤ j := mul_le_mul_iff_left₀ hm

theorem gridAdd (hm : 0 < m) (i j : NN h) :
    grid hm (i+j) ≤ grid hm i + grid hm j ∧
      grid hm i + grid hm j ≤ grid hm (i+j) := by
  change (i+j)*(m*m) ≤ (i*m+j*m)*m ∧ (i*m+j*m)*m ≤ (i+j)*(m*m)
  rw [← add_mul,← mul_assoc]; exact ⟨le_rfl,le_rfl⟩

theorem rescale (a : Q h) (hm : 0 < m) (t : NN h) (mt : m = a.d*t) :
    ∃ i : NN h, grid hm i ≤ a ∧ a ≤ grid hm i := by
  refine ⟨a.n*t,?_⟩
  change a.n*t*a.d ≤ a.n*m ∧ a.n*m ≤ a.n*t*a.d
  rw [mt,mul_right_comm,mul_assoc]; exact ⟨le_rfl,le_rfl⟩

theorem simultaneous (r s a b : Q h) :
    ∃ (m : NN h) (hm : 0 < m) (i j k l : NN h),
      (grid hm i ≤ r ∧ r ≤ grid hm i) ∧ (grid hm j ≤ s ∧ s ≤ grid hm j) ∧
      (grid hm k ≤ a ∧ a ≤ grid hm k) ∧ (grid hm l ≤ b ∧ b ≤ grid hm l) := by
  have hm := mul_pos (mul_pos r.pos s.pos) (mul_pos a.pos b.pos)
  obtain ⟨i,hi⟩ := rescale r hm (s.d*(a.d*b.d)) (by ac_rfl)
  obtain ⟨j,hj⟩ := rescale s hm (r.d*(a.d*b.d)) (by ac_rfl)
  obtain ⟨k,hk⟩ := rescale a hm (b.d*(r.d*s.d)) (by ac_rfl)
  obtain ⟨l,hl⟩ := rescale b hm (a.d*(r.d*s.d)) (by ac_rfl)
  exact ⟨_,hm,i,j,k,l,hi,hj,hk,hl⟩

theorem zeroNum (p : Q h) (le : p ≤ 0) : p.n = 0 := by
  change p.n * 1 ≤ 0 * p.d at le
  rw [mul_one,zero_mul] at le
  exact le_antisymm le (NN.nonneg _)

theorem cancelZero (p : Q h) : p ≤ p+0 ∧ p+0 ≤ p := by
  exact ⟨plusSelf p 0,by
    change (p.n*1+0*p.d)*p.d ≤ p.n*(p.d*1)
    rw [zero_mul,mul_one,mul_one,add_zero]⟩

theorem zeroCancel (p : Q h) : p ≤ 0+p ∧ 0+p ≤ p := by
  exact ⟨selfPlus 0 p,by
    change (0*p.d+p.n*1)*p.d ≤ p.n*(1*p.d)
    rw [zero_mul,mul_one,one_mul,zero_add]⟩
end Q

end
namespace ZF
variable (h : ZF z w) {s : V}
include h

theorem permitLower (cx : cut z w x) {a b : Q h} (pa : permits x a) (ba : b ≤ a) :
    permits x b := by
  rcases pa with eq|ax
  · left
    have le : a ≤ 0 := by
      change a.n * 1 ≤ 0 * a.d
      rw [eq,zero_mul,zero_mul]
    exact b.zeroNum (ba.trans le)
  · exact .inr (h.lowerQ cx ax ba)

theorem budgetSplit (cx : cut z w x) (cy : cut z w y) (add : plus z w x y s)
    (p : Q h) (small : p.below s) :
    ∃ a b : Q h, permits x a ∧ permits y b ∧ p < a+b := by
  rcases (((h.plus_iff_rational cx cy).mp add).2 p).mp small with px|py|⟨a,b,ax,by',lt⟩
  · obtain ⟨a,ax,pa⟩ := h.upQ cx px
    exact ⟨a,0,.inr ax,.inl rfl,lt_of_lt_of_le pa (a.plusSelf 0)⟩
  · obtain ⟨b,by',pb⟩ := h.upQ cy py
    exact ⟨0,b,.inl rfl,.inr by',lt_of_lt_of_le pb (Q.selfPlus 0 b)⟩
  · exact ⟨a,b,.inr ax,.inr by',lt⟩

theorem spend (cx : cut z w x) {a b c : Q h} (ha : permits x a)
    (le : b+c ≤ a) (pos : 0 < b) : (b+c).below x := by
  rcases h.permitLower cx ha le with eq|v
  · have t := (Q.positive (b+c)).mp (lt_of_lt_of_le pos (b.plusSelf c))
    exact (t.ne eq.symm).elim
  · exact v

/-- A response function need only have internal action on every common
denominator grid. No separability or countability assumption on the model. -/
theorem responseSplit (cx : cut z w x) (cy : cut z w y) (add : plus z w x y s)
    (r t : Q h) (room : (r+t).below s) (F : Q h → Q h → Prop)
    (graphs : ∀ (m : NN h) (hm : 0 < m), ∃ T, ∀ i j,
      NN.chooseL T i j ↔ F (Q.grid hm i) (Q.grid hm j))
    (legal : ∀ a b, pays x y r a b → (F a b → 0 < a) ∧ (¬F a b → 0 < b)) :
    ∃ u v : Q h, t ≤ u + v ∧ sideLeft x y r F u ∧ sideRight x y r F v := by
  obtain ⟨a,b,ax,by',lt⟩ := h.budgetSplit cx cy add _ room
  obtain ⟨m,hm,i,j,k,l,hi,hj,hk,hl⟩ := Q.simultaneous r t a b
  let q := Q.grid hm
  have gridlt : q (i+j) < q (k+l) :=
    lt_of_le_of_lt ((Q.gridAdd hm i j).1.trans (Q.plusLe hi.1 hj.1))
      (lt_of_lt_of_le lt ((Q.plusLe hk.2 hl.2).trans (Q.gridAdd hm k l).2))
  have room' : i+j < k+l := (mul_lt_mul_iff_left₀ hm).mp gridlt
  obtain ⟨T,eq⟩ := graphs m hm
  have pay {p q' : NN h} (o : NN.offer i k l p q') : pays x y r (q p) (q q') := by
    obtain ⟨e',pk,ql⟩ := o
    exact ⟨h.permitLower cx ax (((Q.gridLe hm _ _).mpr pk).trans hk.1),
      h.permitLower cy by' (((Q.gridLe hm _ _).mpr ql).trans hl.1),
      hi.2.trans (e' ▸ (Q.gridAdd hm p q').1)⟩
  obtain ⟨u,v,jv,lu,rv⟩ := NN.switchBudget T room' (by
    intro p q' o
    have f := legal _ _ (pay o)
    exact ⟨fun a => (Q.positive _).mp (f.1 ((eq _ _).mp a)),
      fun b => (Q.positive _).mp (f.2 (fun a => b ((eq _ _).mpr a)))⟩)
  refine ⟨q u,q v,hj.2.trans (((Q.gridLe hm _ _).mpr jv).trans (Q.gridAdd hm u v).1),?_,?_⟩
  · rcases lu with u0|⟨p,d,o,pd,e'⟩
    · exact .inl u0
    have sel := (eq _ _).mp pd
    have le := (Q.gridAdd hm p u).2
    rw [e'] at le
    exact .inr ⟨q p,q d,pay o,sel,h.spend cx ax (le.trans hk.1)
      ((legal _ _ (pay o)).1 sel)⟩
  · rcases rv with v0|⟨p,d,o,pd,e'⟩
    · exact .inl v0
    have sel := mt (eq _ _).mpr pd
    have le := (Q.gridAdd hm d v).2
    rw [e'] at le
    exact .inr ⟨q p,q d,pay o,sel,h.spend cy by' (le.trans hl.1)
      ((legal _ _ (pay o)).2 sel)⟩
end ZF
end IU842
