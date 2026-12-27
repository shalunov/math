import IURotation

/-! C-infinity neighborhoods and a geometric series gauge on *chosen lifts*. -/
noncomputable section
open Filter Function Topology Set
open scoped ContDiff
namespace ToralAbC
variable {f g h : Lift} {r s : ℝ} {i k : ℕ}

theorem Both.mono (hb : Both k r f g) (hi : i ≤ k) (hrs : r ≤ s) : Both i s f g :=
  ⟨hb.1.mono hi hrs, hb.2.mono hi hrs⟩
theorem Both.symm (hb : Both k r f g) : Both k r g f := ⟨hb.1.symm,hb.2.symm⟩
theorem Both.trans (hb : Both k r f g) (hc : Both k s g h) : Both k (r+s) f h :=
  ⟨hb.1.trans hc.1,hb.2.trans hc.2⟩

instance smoothTopology : TopologicalSpace Lift where
  IsOpen U := ∀ f ∈ U, ∃ k r, 0 < r ∧ ∀ g, Both k r f g → g ∈ U
  isOpen_univ := fun _ _ => ⟨0,1,one_pos,fun _ _ => mem_univ _⟩
  isOpen_inter := by
    intro U W hU hW f hf
    obtain ⟨i,r,hr,h⟩ := hU f hf.1
    obtain ⟨j,s,hs,h'⟩ := hW f hf.2
    exact ⟨max i j,min r s,lt_min hr hs,fun g hb =>
      ⟨h g (hb.mono (le_max_left _ _) (min_le_left _ _)),
       h' g (hb.mono (le_max_right _ _) (min_le_right _ _))⟩⟩
  isOpen_sUnion := by
    intro S hS f hf
    obtain ⟨U,hU,hu⟩ := mem_sUnion.mp hf
    obtain ⟨i,r,hr,h⟩ := hS U hU f hu
    exact ⟨i,r,hr,fun g hb => mem_sUnion.mpr ⟨U,hU,h g hb⟩⟩

/-- Infimum of the normalized simultaneous bound d_k/(1+d_k), capped at one.
We keep the specified lifts at order zero instead of minimizing over deck shifts. -/
def cap (k : ℕ) (f g : Lift) : ℝ :=
  sInf (insert 1 {t | ∃ r : ℝ, 0 ≤ r ∧ Both k r f g ∧ t = r / (1+r)})

theorem cap_range (k : ℕ) (f g : Lift) : 0 ≤ cap k f g ∧ cap k f g ≤ 1 := by
  have h : ∀ t ∈ insert (1 : ℝ) {t | ∃ r : ℝ, 0 ≤ r ∧ Both k r f g ∧ t = r/(1+r)},
      (0 : ℝ) ≤ t := by
    rintro t (rfl|⟨r,hr,_,rfl⟩)
    · exact zero_le_one
    · positivity
  exact ⟨le_csInf (insert_nonempty _ _) h,csInf_le ⟨0,h⟩ (mem_insert _ _)⟩

theorem Both.cap_le (hb : Both k r f g) (hr : 0 ≤ r) : cap k f g ≤ r := by
  have he : r / (1+r) ≤ r := div_le_self hr (le_add_of_nonneg_right hr)
  refine le_trans (csInf_le ?_ (mem_insert_of_mem _ ⟨r,hr,hb,rfl⟩)) he
  refine ⟨0,?_⟩
  rintro t (rfl|⟨s,hs,_,rfl⟩)
  · exact zero_le_one
  · positivity

def weight (i : ℕ) := (1/2 : ℝ) ^ (i+1)
def gap (f g : Lift) := ∑' i, weight i * cap (i+1) f g

theorem sw : Summable weight := (summable_nat_add_iff 1).mpr
  (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))

theorem tw (k : ℕ) : (∑' i, weight (i + k)) = (1/2 : ℝ)^k := by
  simp only [weight, add_assoc, pow_add]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

theorem Both.gap_le (hb : Both k r f g) (hr : 0 ≤ r) :
    gap f g ≤ r + (1/2 : ℝ)^k := by
  have hw (i : ℕ) : 0 ≤ weight i := by unfold weight; positivity
  have ht : Summable (fun i => weight i * cap (i+1) f g) :=
    sw.of_nonneg_of_le (fun i => mul_nonneg (hw i) (cap_range _ _ _).1)
      (fun i => mul_le_of_le_one_right (hw i) (cap_range _ _ _).2)
  unfold gap
  rw [← ht.sum_add_tsum_nat_add k]
  apply add_le_add
  · calc
      _ ≤ ∑ i ∈ Finset.range k, weight i * r := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left ((hb.mono (Finset.mem_range.mp hi) le_rfl).cap_le hr)
          (hw i)
      _ ≤ ∑' i, weight i * r := (sw.mul_right r).sum_le_tsum _
        (fun i _ => mul_nonneg (hw i) hr)
      _ = r := by
        have h := tw 0
        simp only [add_zero, pow_zero] at h
        rw [tsum_mul_right,h,one_mul]
  · rw [← tw k]
    exact ((summable_nat_add_iff k).mpr ht).tsum_le_tsum
      (fun i => mul_le_of_le_one_right (hw _) (cap_range _ _ _).2)
      ((summable_nat_add_iff k).mpr sw)

/-- The prescribed tolerances from (4.34). -/
structure Tolerances where
  ε : ℕ → ℝ
  pos : ∀ n, 0 < ε n
  sum : Summable ε
  small : ∀ n, tail ε (n+1) < ε n / 4

namespace Tolerances
variable (e : Tolerances)
def d (n : ℕ) := e.ε n / 16
def K (n : ℕ) := n + ⌈8 / e.ε n⌉₊
theorem dpos (n : ℕ) : 0 < e.d n := div_pos (e.pos n) (by norm_num)
theorem dsummable : Summable e.d := e.sum.div_const _
theorem order (n : ℕ) : n ≤ e.K n := Nat.le_add_right _ _
theorem decreasing : Antitone e.ε := by
  apply antitone_nat_of_succ_le
  intro n
  have h : e.ε (n+1) ≤ tail e.ε (n+1) := by
    simpa only [zero_add,tail] using ((summable_nat_add_iff (n+1)).mpr e.sum).le_tsum 0
      (fun i _ => (e.pos _).le)
  linarith [e.small n,e.pos n]
theorem mono : Monotone e.K := fun _ _ hij =>
  Nat.add_le_add hij (Nat.ceil_mono (div_le_div_of_nonneg_left (by norm_num)
    (e.pos _) (e.decreasing hij)))
theorem high (n : ℕ) : (1/2 : ℝ)^(e.K n) ≤ e.ε n / 8 := by
  have ht : (8 : ℝ) / e.ε n ≤ (2:ℝ)^(e.K n) := by
    apply le_trans (Nat.le_ceil _)
    exact_mod_cast le_trans (Nat.le_add_left _ n) (Nat.lt_two_pow_self (n := e.K n)).le
  rw [div_pow, one_pow,div_le_div_iff₀ (by positivity) (by norm_num)]
  rw [div_le_iff₀ (e.pos n)] at ht
  linarith
theorem tail_small (n : ℕ) : tail e.d n < e.ε n / 8 := by
  have he : tail e.d n = (e.ε n + tail e.ε (n+1)) / 16 := by
    unfold tail d
    rw [tsum_div_const, ((summable_nat_add_iff n).mpr e.sum).tsum_eq_zero_add]
    simp only [zero_add, add_assoc, add_comm 1 n]
  rw [he]
  linarith [e.pos n,e.small n]
end Tolerances
end ToralAbC
