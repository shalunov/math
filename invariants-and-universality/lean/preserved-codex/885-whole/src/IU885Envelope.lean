import IU885Cells

/-! The prefix product is bounded by 1 + twice the running cost, hence by
two. Cross products avoid an ambient real-number interpretation. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

variable {i m x y : M} {d a b : Amount M}

theorem count_power_zero : card (power (∅ₘ : M)) = 1 := by
  apply Num.ext
  have s := (sizeAt k_empty.power (i:=num 1)).mp
    ⟨num_nat 1,power_zero_size ((model M).power_spec ∅ₘ)⟩
  exact s.symm.trans (count_one M).symm

theorem count_power_next (k : i ∈ₘ ωₘ) :
    card (power (succ i)) = card (power i) + card (power i) := by
  let a := card (power i)
  have z := ((sizeAt (k_nat i k).power).mpr rfl).2
  have w := double_size (nat822.mp a.ok) (a.adds a) z ((model M).power_spec i)
    ((model M).power_spec (succ i))
  exact Num.ext ((sizeAt (k_nat _ (next_nat k)).power).mp
    ⟨nat822.mp (a+a).ok,w⟩).symm

theorem count_power_pos (k : i ∈ₘ ωₘ) : 0 < card (power i) :=
  card_pos (k_nat i k).power (power_spec.mpr (empty_sub i))

noncomputable def envelope (a : Amount M) (p : 0 < d) : Price M :=
  ⟨a+a.next,d*a.next,mul_pos p a.npos⟩

theorem envelope_le (a : Amount M) (p : 0 < d) :
    envelope a p ≤ (⟨2,d,p⟩ : Price M) := by
  change (a+a.next)*d ≤ 2*(d*a.next)
  rw [two_mul,mul_comm d,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right a.less_next.le p.le) le_rfl

theorem product_bound (p : 0 < d) (l : a < b) :
    envelope a p ≤ scale (charge a).b (envelope b (add_pos p p)) := by
  have next : a.next ≤ b := le_of_not_gt fun lt => by
    rcases (a.is_next _).mp lt with v|v
    · exact not_lt_of_ge l.le v
    · exact (ne_of_gt l) (Num.ext v)
  obtain ⟨c,h⟩ : ∃ c : Amount M, a.next+c = b := by
    rcases next.eq_or_lt with g|g
    · exact ⟨0,(add_zero _).trans g⟩
    obtain ⟨c,_,t⟩ := Num.delta g
    exact ⟨c,t⟩
  let H := (1+1)*a.next*a.next.next
  change (a+a.next)*(H*((d+d)*b.next)+(d+d)*b.next) ≤
    (H*(b+b.next)+H*(b+b.next))*(d*a.next)
  apply le_trans (le_add_of_nonneg_right
    (2*d*(a+2+c*(2*a*a+4*a+3))).nonneg)
  apply le_of_eq
  dsimp only [H]
  subst b
  simp only [←Num.succ_one]
  ring

def LimitAt (i m x : M) := ∃ P d t z r, IU845.Power i P ∧ SizeAt P d ∧ IsSucc m t ∧
  IU845.Add ωₘ m t z ∧ IU845.Mul ωₘ d t r ∧ ¬edge x z r

theorem limit_iff (k : i ∈ₘ ωₘ) :
    LimitAt i a.val x ↔ ¬code (envelope a (count_power_pos k)) ∈ₘ x := by
  have h := (model M).power_spec i
  have l := (k_nat _ k).power
  constructor
  · rintro ⟨P,z,t,v,r,w,g,u,f,y,e⟩
    obtain rfl : P = power i := ZF.ext (fun j => (w j).trans (h j).symm)
    obtain rfl := (sizeAt l).mp g
    obtain rfl : t = a.next.val := (succ_eq u).trans (succ_eq a.is_next).symm
    obtain rfl : v = (a+a.next).val := (add_at (a:=a) (b:=a.next)).mp f
    obtain rfl := (mul_at (a:=card (power i)) (b:=a.next)).mp y
    exact fun z => e (edge_iff.mpr z)
  · exact fun e => ⟨_,_,_,_,_,h,(sizeAt l).mpr rfl,a.is_next,add_at.mpr rfl,
      mul_at.mpr rfl,fun q => e (edge_iff.mp q)⟩

theorem limit_step (k : i ∈ₘ ωₘ) (l : a < b) (c : Capped (charge a).b.val x y)
    (hx : IU845.UnitCut ωₘ x) (hy : IU845.UnitCut ωₘ y) (v : LimitAt i a.val x) :
    LimitAt (succ i) b.val y := by
  apply (limit_iff (next_nat k)).mpr
  intro h
  have pd := count_power_pos k
  have e : code (envelope b (add_pos pd pd)) ∈ₘ y := by
    change op (b+b.next).val ((card (power (succ i))*b.next).val) ∈ₘ y at h
    rw [count_power_next k] at h
    exact h
  exact (limit_iff k).mp v (price_down hx ((capped_iff hy).mp c _ e) (product_bound pd l))

