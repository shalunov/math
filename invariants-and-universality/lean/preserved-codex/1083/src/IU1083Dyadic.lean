import IU1083Counts

/-! Uniform strict upper comparisons by finite counts with dyadic slack.
The denominator for level m+r+k simultaneously clears both error terms. -/
noncomputable section
namespace IU1083.FO.Counts
open IU1082 IUActualGroundForcing ZFSet Represented Numbers Text IU1083.Bracket
open MeasureTheory Filter
open InvariantsUniversality.JPCube (fairHaar)
open scoped Classical ENNReal Topology
variable {M U V : Z} {n : ℕ}

def err (k : ℕ) := (2⁻¹ : ℝ≥0∞)^k

theorem err_pos (k : ℕ) : 0 < err k :=
  pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_pos.mpr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).ne')

theorem err_small {ε : ℝ≥0∞} (h : 0 < ε) : ∃ k, err k < ε :=
  ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (show (2⁻¹ : ℝ≥0∞) < 1 from
    ENNReal.inv_lt_one.mpr (by norm_num))).eventually (gt_mem_nhds h)).exists

theorem slack {a c : ℝ≥0∞} (ha : a ≠ ⊤) : a < c ↔ ∃ r, a + err r ≤ c := by
  constructor
  · intro h
    obtain ⟨r,k⟩ := err_small (tsub_pos_of_lt h)
    exact ⟨r,by rw [add_comm]; exact (add_le_add_left k.le _).trans_eq (tsub_add_cancel_of_le h.le)⟩
  · rintro ⟨r,h⟩
    exact (ENNReal.lt_add_right ha (err_pos r).ne').trans_le h

def cost (U : Z) (m : ℕ) := ((marked U m).card : ℝ≥0∞) / 2^m
theorem cost_mono (U : Z) : Monotone (cost U) := by
  intro i j h
  unfold cost
  rw [← finite_price,← finite_price]
  apply measure_mono
  rintro x ⟨w,a,b,c⟩
  exact ⟨w,a.trans h,b,c⟩

theorem le_all (U V : Z) (r k : ℕ) (a : ℝ≥0∞) :
    price U + price V + err r ≤ a ↔
      ∀ m, cost U (m+r+k) + cost V (m+r+k) + err r ≤ a := by
  change (⨆ i, cost U i) + (⨆ j, cost V j) + err r ≤ a ↔ _
  constructor
  · exact fun h m => (add_le_add_left
      (add_le_add (le_iSup _ (m+r+k)) (le_iSup _ (m+r+k))) _).trans h
  · intro h
    rw [ENNReal.iSup_add,ENNReal.iSup_add]
    apply iSup_le
    intro i
    rw [ENNReal.add_iSup,ENNReal.iSup_add]
    apply iSup_le
    intro j
    refine le_trans ?_ (h (i+j))
    exact add_le_add_left (add_le_add (cost_mono U (by omega)) (cost_mono V (by omega))) _

theorem scale (m r k t : ℕ) :
    cost U (m+r+k) + cost V (m+r+k) + err r ≤ (t : ℝ≥0∞) + err k ↔
      (marked U (m+r+k)).card + (marked V (m+r+k)).card + 2^(m+k) ≤ t*2^(m+r+k) + 2^(m+r) := by
  have zero (n : ℕ) : (2:ℝ≥0∞)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  have fin (n : ℕ) : (2:ℝ≥0∞)^n ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have s (i j : ℕ) : err j * 2^(i+j) = 2^i := by
    rw [err,← ENNReal.inv_pow,pow_add,mul_comm ((2 : ℝ≥0∞)^i),← mul_assoc,
      ENNReal.inv_mul_cancel (zero _) (fin _),one_mul]
  have l : err r * 2^(m+r+k) = 2^(m+k) := by rw [Nat.add_right_comm m r k,s]
  rw [← ENNReal.mul_le_mul_iff_left (zero (m+r+k)) (fin _),add_mul,add_mul,add_mul,
    l,s,cost,cost,ENNReal.div_mul_cancel (zero _) (fin _),ENNReal.div_mul_cancel (zero _) (fin _)]
  norm_cast

theorem strict (U V : Z) (k t : ℕ) :
    price U + price V < (t : ℝ≥0∞) + err k ↔
      ∃ r, ∀ m : ℕ, (marked U (m+r+k)).card + (marked V (m+r+k)).card + 2^(m+k) ≤
        t*2^(m+r+k) + 2^(m+r) := by
  have ha : price U + price V ≠ ⊤ := by
    rw [price_eq,price_eq]
    exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩
  rw [slack ha]
  exact exists_congr fun r => (le_all U V r k _).trans (forall_congr' fun m => scale m r k t)

def Pow (i z : Z) := ∃ j : ℕ, i = nat j ∧ z = nat (2^j)
theorem pow_def (i z : Fin n) : Represented (fun _ e => Pow (e i) (e z)) := by
  have h : Represented (fun M e => Number (e i) ∧ ∃ w ∈ M, w = nat 1 ∧
      Run M (e i) w (e z) (fun u v => Plus u u v)) := by
    apply both (number_def _)
    apply Represented.some
    apply both
    · exact code_def true 0
    exact run_def i.succ 0 z.succ (fun _ _ u v => Plus u u v) (fun _ u v => plus_def u u v)
  refine h.change fun M b e he => ?_
  have r (j : ℕ) : Run M (nat j) (nat 1) (e z) (fun u v => Plus u u v) ↔
      e z = nat (2^j) := by
    simpa only [pow_zero] using iter (n := j) b (r := fun u v => Plus u u v)
      (fun m => 2^m) (fun _ _ => by rw [Plus,binary_iff,pow_succ,mul_two]) (he z)
  constructor
  · rintro ⟨⟨j,hj⟩,_,_,rfl,k⟩
    rw [← hj] at k
    exact ⟨j,hj.symm,(r j).mp k⟩
  · rintro ⟨j,hj,u⟩
    exact ⟨⟨j,hj.symm⟩,_,natural b _,rfl,by rw [hj]; exact (r j).mpr u⟩

end IU1083.FO.Counts
