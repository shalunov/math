module
public import Slope9
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo
variable {r B : ℕ} {D : ℕ → ℝ → ℝ} {t : ℝ}

/-- The kth derivative of t ↦ D i (t^r) * t^a, expanded one step at a time. -/
def flow (r : ℕ) (D : ℕ → ℝ → ℝ) : ℕ → ℕ → ℕ → ℝ → ℝ
  | 0,i,a,t => D i (t^r) * t^a
  | k+1,i,a,t => (a:ℝ) * flow r D k i (a-1) t +
      (r:ℝ) * flow r D k (i+1) (r-1+a) t

def major (r B : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,i,_ => 2^(i-1) * B * (2^i)^(i-1)
  | k+1,i,a => a * major r B k i (a-1) + r * major r B k (i+1) (r-1+a)

theorem pow_open (hr : 0 < r) (ht : t ∈ Ioo (0:ℝ) 1) : t^r ∈ Ioo (0:ℝ) 1 :=
  ⟨pow_pos ht.1 _,pow_lt_one₀ ht.1.le ht.2 hr.ne'⟩

theorem flow_deriv (h : Profile r B D) (ht : t ∈ Ioo (0:ℝ) 1)
    (k i a : ℕ) (hk : i+k < r) :
    HasDerivAt (flow r D k i a) (flow r D (k+1) i a t) t := by
  induction k generalizing i a with
  | zero =>
    have hx := pow_open (r := r) (by omega) ht
    have hd := h.diff i hk (t^r) ⟨hx.1,hx.2.trans (by norm_num)⟩
    have H := (hd.comp t (hasDerivAt_pow r t)).mul (hasDerivAt_pow a t)
    simp only [flow]
    convert H using 1 <;> try rfl
    simp only [Function.comp_apply,pow_add]
    rw [show npowRec r t = t^r from rfl]
    ring
  | succ k ih =>
    have H := ((ih i (a-1) (by omega)).const_mul (a:ℝ)).add
      ((ih (i+1) (r-1+a) (by omega)).const_mul (r:ℝ))
    exact H

theorem flow_le (h : Profile r B D) (ht : t ∈ Ioo (0:ℝ) 1)
    (k i a : ℕ) (hi : 0 < i) (hk : i+k ≤ r) (ha : r*(i-1)+k ≤ a) :
    |flow r D k i a t| ≤ (major r B k i a : ℝ) := by
  induction k generalizing i a with
  | zero =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have he := endpoint_bound h j hk (pow_open (r := r) (by omega) ht)
    rw [← pow_mul] at he
    simp only [flow,abs_mul,abs_pow,abs_of_pos ht.1,major,Nat.succ_sub_one]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.1.le ht.2.le ha)
      (abs_nonneg _)).trans he
  | succ k ih =>
    have ha' : r*((i+1)-1)+k ≤ r-1+a := by
      rw [Nat.add_sub_cancel]
      have he : r*i = r*(i-1)+r := by
        calc
          r*i = r*((i-1)+1) := by rw [Nat.sub_add_cancel hi]
          _ = _ := by rw [Nat.mul_add,Nat.mul_one]
      omega
    have h1 := ih i (a-1) hi (by omega) (by omega)
    have h2 := ih (i+1) (r-1+a) (by omega) (by omega) ha'
    rw [flow,major]
    apply (abs_add_le ..).trans
    simp only [abs_mul,Nat.abs_cast,Nat.cast_add,Nat.cast_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
      (mul_le_mul_of_nonneg_left h2 (by positivity))

theorem full_bound (h : Profile r B D) (hr : 0 < r) (ht : t ∈ Ioo (0:ℝ) 1)
    (k : ℕ) (hk : k ≤ r) :
    |flow r D k 0 0 t| ≤ (↑(1 + major r B k 0 0) : ℝ) := by
  cases k with
  | zero =>
    simp only [flow,pow_zero,mul_one,Nat.cast_add,Nat.cast_one]
    exact (h.value _ (pow_open hr ht)).trans (le_add_of_nonneg_right (by positivity))
  | succ k =>
    have he := flow_le h ht k 1 (r-1) (by omega) (by omega) (by simp;omega)
    rw [flow,major]
    simp only [Nat.cast_zero,zero_mul,zero_add,add_zero,abs_mul,Nat.abs_cast,
      Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg r)).trans
      (le_add_of_nonneg_left zero_le_one)
end EAC.ResultI.Count.HP.Geo
end
