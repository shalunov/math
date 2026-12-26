import ICBounds
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}
variable {i j k l m n f g p q u v t r s A B C D' H F R J K X T U Y : V}
noncomputable section
set_option maxRecDepth 7500
set_option maxHeartbeats 5000000
variable {h : ZF z w}

namespace Q
theorem swapMul (p q : Q h) : p*q = q*p := by
  cases p; cases q
  simp only [show ∀ a b : Q h, a*b = ⟨a.n*b.n,a.d*b.d,mul_pos a.pos b.pos⟩ from
    fun _ _ => rfl]
  congr 1 <;> apply mul_comm

theorem pmul {p q r s : Q h} (pq : p ≤ q) (rs : r ≤ s) : p*r ≤ q*s := by
  rw [compareLe]
  change p.n*r.n*(q.d*s.d) ≤ q.n*s.n*(p.d*r.d)
  rw [mul_mul_mul_comm,mul_mul_mul_comm q.n]
  exact mul_le_mul pq rs (NN.nonneg _) (NN.nonneg _)

theorem pmulLt {p q r : Q h} (pq : p < q) (pr : 0 < r.n) : p*r < q*r := by
  change p.n*r.n*(q.d*r.d) < q.n*r.n*(p.d*r.d)
  rw [mul_mul_mul_comm,mul_mul_mul_comm q.n]
  exact mul_lt_mul_of_pos_right pq (mul_pos pr r.pos)

theorem distL (p q r : Q h) : (p+q)*r ≤ p*r+q*r ∧ p*r+q*r ≤ (p+q)*r := by
  have eq : ((p+q)*r).n * (p*r+q*r).d = (p*r+q*r).n * ((p+q)*r).d := by
    change (p.n*q.d+q.n*p.d)*r.n*(p.d*r.d*(q.d*r.d)) =
      (p.n*r.n*(q.d*r.d)+q.n*r.n*(p.d*r.d))*(p.d*q.d*r.d)
    simp only [add_mul]
    congr 1 <;> ac_rfl
  exact ⟨eq.le,eq.ge⟩

theorem lowerFactor {t a : Q h} (ta : t < a) : ∃ b : Q h, b < 1 ∧ t < a*b := by
  obtain ⟨u,tu,ua⟩ := Q.interpolate ta
  have ap := (positive a).mp (lt_of_le_of_lt (nonneg u) ua)
  let b : Q h := ⟨u.n*a.d,u.d*a.n,mul_pos u.pos ap⟩
  refine ⟨b,(ltOne b).mpr (show u.n*a.d < u.d*a.n by rw [mul_comm u.d]; exact ua),?_⟩
  apply lt_of_lt_of_le tu
  rw [compareLe]
  change u.n*(a.d*(u.d*a.n)) ≤ a.n*(u.n*a.d)*u.d
  exact le_of_eq (by ac_rfl)
end Q

def priced845 (w x y a b : V) := ∃ i j k l s t,
  G x i j ∧ G y k l ∧ nprod w i k s ∧ nprod w j l t ∧ ratioLt w a b s t

namespace Mass
variable {u v : Mass h}

theorem belowTyped {x : Mass h} (r : G x.val i j) : rat z w i j :=
  ⟨(x.ok.1.typed r).1,(x.ok.1.typed r).2⟩

theorem price (x y : Mass h) (p : Q h) :
    priced845 w x.val y.val p.n.val p.d.val ↔
      ∃ a b : Q h, a.below x.val ∧ b.below y.val ∧ p < a*b := by
  constructor
  · rintro ⟨i,j,k,l,s,t,hx,hy,hs,ht,lt⟩
    let a := Q.ofRat h (belowTyped (x := x) hx)
    let b := Q.ofRat h (belowTyped (x := y) hy)
    rw [h.prodUnique hs (NN.mul a.n b.n),h.prodUnique ht (NN.mul a.d b.d)] at lt
    exact ⟨a,b,hx,hy,(NN.ratio (i := p.n) (j := p.d) (k := a.n*b.n)
      (l := a.d*b.d)).mp lt⟩
  · rintro ⟨a,b,hx,hy,lt⟩
    exact ⟨_,_,_,_,_,_,hx,hy,NN.mul a.n b.n,NN.mul a.d b.d,
      (NN.ratio (i := p.n) (j := p.d) (k := a.n*b.n) (l := a.d*b.d)).mpr lt⟩

theorem makeProd (x y : Mass h) :
    ∃ r, cut z w r ∧ ∀ p : Q h, p.below r ↔
      ∃ a b : Q h, a.below x.val ∧ b.below y.val ∧ p < a*b := by
  have : Nonempty V := ⟨z⟩
  apply h.makeCut (priced845 w x.val y.val) (by fm) _ (price x y)
  · obtain ⟨a,na⟩ := h.bound x.ok
    obtain ⟨b,nb⟩ := h.bound y.ok
    refine ⟨a*b,?_⟩
    rintro ⟨u,v,ux,vy,lt⟩
    exact lt.not_ge (Q.pmul (Q.le_of_not_lt fun au => na (h.downQ x.ok ux au))
      (Q.le_of_not_lt fun bv => nb (h.downQ y.ok vy bv)))
  · rintro p q ⟨a,b,ax,by',l⟩ pq
    exact ⟨a,b,ax,by',lt_trans pq l⟩
  · rintro p ⟨a,b,ax,by',l⟩
    obtain ⟨q,pq,t⟩ := Q.interpolate l
    exact ⟨q,⟨a,b,ax,by',t⟩,pq⟩

instance : Mul (Mass h) := ⟨fun x y => ⟨(makeProd x y).choose,(makeProd x y).choose_spec.1⟩⟩

theorem readProd (x y : Mass h) (p : Q h) : p.below (x*y).val ↔
    ∃ a b : Q h, a.below x.val ∧ b.below y.val ∧ p < a*b :=
  (makeProd x y).choose_spec.2 p

theorem prodPermits {a b : Q h} (ax : permits u.val a) (by' : permits v.val b) :
    permits (u*v).val (a*b) := by
  by_cases az : a.n = 0
  · exact .inl (show a.n*b.n = 0 by rw [az,zero_mul])
  by_cases bz : b.n = 0
  · exact .inl (show a.n*b.n = 0 by rw [bz,mul_zero])
  obtain ⟨c,cu,ac⟩ := h.upQ u.ok (ax.resolve_left az)
  exact .inr ((readProd _ _ _).mpr ⟨c,b,cu,by'.resolve_left bz,
    Q.pmulLt ac (lt_of_le_of_ne (NN.nonneg _) (Ne.symm bz))⟩)

end Mass
end
end IU842
