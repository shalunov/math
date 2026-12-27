import IU234Nested

/-! Exact residue counts and the density estimate for a branch. -/
open Set Filter Topology Function
open InvariantsUniversality.PrimeExtension InvariantsUniversality.Resampling
open scoped Classical
noncomputable section
namespace IU234.Direct

def cut (A : Set ℕ) (n : ℕ) := (Finset.range n).filter fun i => i ∈ A

theorem residue_count (n k r : ℕ) (hr : r < 2^k) :
    (cut (residue k r) n).card = n / 2^k + if r < n % 2^k then 1 else 0 := by
  let d := 2^k
  have pd : 0 < d := by positivity
  change r < d at hr
  unfold cut
  change _ =
    n / d + if r < n % d then 1 else 0
  conv_rhs => rw [← Finset.card_range (n / d + if r < n % d then 1 else 0)]
  refine Finset.card_bij (fun i _ => i / d) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter,Finset.mem_range] at hi
    rw [Finset.mem_range]
    change i < n ∧ i % d = r at hi
    have h : i / d ≤ n / d := Nat.div_le_div_right hi.1.le
    rcases h.eq_or_lt with e|l
    · have p := Nat.mod_add_div i d
      rw [e,hi.2] at p
      have q := Nat.mod_add_div n d
      split <;> omega
    · omega
  · intro i hi j hj he
    have p := Nat.mod_add_div i d
    have q := Nat.mod_add_div j d
    rw [show i % d = r from (Finset.mem_filter.mp hi).2,he] at p
    rw [show j % d = r from (Finset.mem_filter.mp hj).2] at q
    exact p.symm.trans q
  · intro b hb
    rw [Finset.mem_range] at hb
    refine ⟨r + d*b,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_⟩,?_⟩
    · have q := Nat.mod_add_div n d
      by_cases lt : b < n / d
      · have bound := Nat.mul_le_mul_left d (show b+1 ≤ n/d from lt)
        rw [Nat.mul_add, Nat.mul_one] at bound
        omega
      · have eq : b = n / d := by split at hb <;> omega
        rw [eq]
        split at hb <;> omega
    · change (r + d*b) % d = r
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
    · rw [Nat.add_mul_div_left _ _ pd,Nat.div_eq_of_lt hr,zero_add]

theorem support_bound {K : BitIdeal ℕ} {G : ℕ → Set Tape} (b : Branch K G) (k n : ℕ) :
    (cut (bitsSupport b.point) n).card ≤ b.len k + 1 + n / 2^k := by
  have sub : cut (bitsSupport b.point) n ⊆
      Finset.range (b.len k) ∪ cut (residue k (b.a k).r) n := by
    intro i hi
    obtain ⟨a,c⟩ := Finset.mem_filter.mp hi
    by_cases h : i < b.len k
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr h)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨a,b.tail k i (le_of_not_gt h) c⟩)
  apply (Finset.card_le_card sub).trans
  apply (Finset.card_union_le _ _).trans
  rw [Finset.card_range,residue_count _ _ _ (b.a k).lt]
  split <;> omega

theorem support_density {K : BitIdeal ℕ} {G : ℕ → Set Tape} (b : Branch K G) :
    densityZero (bitsSupport b.point) := by
  change Tendsto (fun n : ℕ => ((cut (bitsSupport b.point) n).card : ℝ) / n) atTop (𝓝 0)
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (by positivity),fun ε he => ?_⟩
  have lim : Tendsto (fun k : ℕ => 1/(2:ℝ)^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨k,h⟩ := (lim.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))).exists
  have sm : 1/(2:ℝ)^k < ε/2 := h
  have lim' : Tendsto (fun n : ℕ => ((b.len k:ℝ)+1)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, lim'.eventually
    (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))] with n hn hd
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have a := (div_lt_iff₀ pn).mp (show ((b.len k:ℝ)+1)/(n:ℝ) < ε/2 from hd)
  have p := mul_lt_mul_of_pos_right sm pn
  rw [div_mul_eq_mul_div,one_mul] at p
  have q : ((n / 2^k : ℕ) : ℝ) ≤ (n:ℝ)/2^k := by
    simpa using (Nat.cast_div_le (α := ℝ) (m := n) (n := 2^k))
  have t : ((cut (bitsSupport b.point) n).card : ℝ) ≤
      (b.len k : ℝ) + 1 + ((n / 2^k : ℕ) : ℝ) := by exact_mod_cast support_bound b k n
  exact (div_lt_iff₀ pn).mpr (by linarith)

end IU234.Direct
