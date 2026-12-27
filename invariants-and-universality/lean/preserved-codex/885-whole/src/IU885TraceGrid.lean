import IU885Pack

/-! Minimize the rounded finite-trace density. At that prefix, a definite
loss of suffixes would lower the chosen grid index. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

variable {A B C D m n i j x y z F E Z V W f : M} {a b r : Amount M}

def Tick (A r t : M) := ∃ m D P u v j k, m ∈ₘ ωₘ ∧ Trace A m D ∧ IU845.Power m P ∧
  SizeAt D u ∧ SizeAt P v ∧ IU845.Mul ωₘ r u j ∧ IU845.Mul ωₘ t v k ∧ (j ∈ₘ k ∨ j = k)

theorem tick {t : Amount M} :
    Tick A r.val t.val ↔ ∃ m D, m ∈ₘ ωₘ ∧ Trace A m D ∧ r*card D ≤ t*card (power m) := by
  constructor
  · rintro ⟨m,D,P,u,v,j,k,h,d,p,s,g,l,q,e⟩
    obtain rfl : P = power m := ZF.ext fun i => (p _).trans ((model M).power_spec m i).symm
    have z := (k_nat _ h).power
    obtain rfl := (sizeAt (Column.k_subset z d.sub)).mp s
    obtain rfl := (sizeAt z).mp g
    obtain rfl := mul_at.mp l
    obtain rfl := mul_at.mp q
    exact ⟨m,D,h,d,e⟩
  · rintro ⟨m,D,h,d,e⟩
    have z := (k_nat _ h).power
    exact ⟨m,D,_,_,_,_,_,h,d,(model M).power_spec m,
      (sizeAt (Column.k_subset z d.sub)).mpr rfl,(sizeAt z).mpr rfl,mul_at.mpr rfl,mul_at.mpr rfl,e⟩

theorem grid_min (A : M) (r : Amount M) :
    ∃ (t : Amount M) (m D : M), m ∈ₘ ωₘ ∧ Trace A m D ∧ r*card D ≤ t*card (power m) ∧
      ∀ n E, n ∈ₘ ωₘ → Trace A n E → ¬ r*card E+card (power n) ≤ t*card (power n) := by
  obtain ⟨D,d⟩ := trace A ∅ₘ
  have u := card_le (k_empty (M:=M)).power d.sub
  have i : Tick A r.val r.val := tick.mpr ⟨_,_,zero_nat,d,mul_le_mul_of_nonneg_left u r.nonneg⟩
  obtain ⟨s,l⟩ := least_index (Tick A r.val) (by iu884_formula) ⟨r.val,nat822.mp r.ok,i⟩
  let t : Amount M := ⟨s,nat822.mpr l.1⟩
  obtain ⟨m,T,h,q,p⟩ := (tick (r:=r) (t:=t)).mp l.2.1
  refine ⟨t,m,T,h,q,p,?_⟩
  intro n E k e j
  rcases nat_cases _ l.1 with z|⟨v,w,a⟩
  · have eq : t = 0 := Num.ext (z.trans
      (IU822Internal.zf_zero_unique (zf822 M) zero (Num.is_zero (zf822 M))))
    rw [eq,zero_mul] at j
    exact (not_lt_of_ge j) (add_pos_of_nonneg_of_pos (r*card E).nonneg (count_power_pos k))
  let b : Amount M := ⟨v,nat822.mpr w⟩
  have eq : t = b+1 := by
    rw [b.succ_one]
    exact Num.ext (IU822Internal.zf_succ_unique (zf822 M) a b.is_next)
  rw [eq,add_mul,one_mul] at j
  exact l.2.2 v ((a v).mpr (.inr rfl))
    ((tick (r:=r) (t:=b)).mpr ⟨n,E,k,e,le_of_add_le_add_right j⟩)

theorem loss {d e m n v z t : Amount M} (hm : 0 < m) (coarse : m ≤ a*d)
    (fine : e*m ≤ d*v) (q : v+z = n) (p : a*b*d ≤ t*m) (l : n ≤ b*z) :
    a*b*e+n ≤ t*n := by
  apply (mul_le_mul_iff_left₀ hm).mp
  calc
    _ = a*b*(e*m)+m*n := by ring
    _ ≤ a*b*(d*v)+(a*d)*(b*z) := add_le_add
      (mul_le_mul_of_nonneg_left fine (a*b).nonneg) (mul_le_mul coarse l n.nonneg (a*d).nonneg)
    _ = a*b*d*(v+z) := by ring
    _ ≤ t*m*n := by rw [q]; exact mul_le_mul_of_nonneg_right p n.nonneg
    _ = _ := by ring

theorem sparse (h : Solid A a) (b : Amount M) :
    ∃ m, m ∈ₘ ωₘ ∧ ∀ n Z, n ∈ₘ ωₘ → Absent A m n Z → card Z * b < card (power n) := by
  obtain ⟨t,m,D,k,d,p,q⟩ := grid_min A (a*b)
  refine ⟨m,k,fun n Z l w => ?_⟩
  by_cases mn : Sub m n
  · obtain ⟨E,e⟩ := trace A n
    have u : Sub Z (power n) := fun _ i => power_spec.mpr ((w _).mp i).1
    obtain ⟨V,v,r,c,j⟩ := part u
    have kn := (k_nat _ l).power
    have eq := (sum_card (Column.k_subset kn v) (Column.k_subset kn u) j c).symm
    have f := pack_bound k l mn d e w r
    exact lt_of_not_ge fun z => q n E l e
      (loss (count_power_pos k) (h.2.2.2 _ _ k d) f eq p (by rw [mul_comm b]; exact z))
  have eq : Z = ∅ₘ := no_empty fun _ i => (mn ((w _).mp i).2.1).elim
  rw [eq,empty_card,zero_mul]
  exact count_power_pos l

