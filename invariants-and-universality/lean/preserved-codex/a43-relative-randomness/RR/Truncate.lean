import RR.Box
open MeasureTheory Filter Set RR.Cube RR.Enum RR.Transport
open scoped Classical Topology
namespace RR.Laws
noncomputable section

def window (X : Record) (n d : ℕ) := ∀ i < n+1,
  code i (2^n) (seq d i) 1 0 ∈ X ∧ code i (2^n) (seq d i+1) 0 1 ∈ X

theorem windows (z : Point) (n : ℕ) : ∃ d, window (cuts z) n d := by
  obtain ⟨d,h⟩ := Cube.vector (fun i => ⌊(2:ℝ)^n*(z i).val⌋₊) (n+1)
  refine ⟨d,fun i hi => ?_⟩
  rw [bound_low,bound_high,h i hi]
  have p := mul_nonneg (show (0:ℝ) ≤ 2^n by positivity) (z i).property.1
  push_cast
  constructor <;> linarith [Nat.floor_le p,Nat.lt_floor_add_one ((2:ℝ)^n*(z i).val)]

def width (n : ℕ) := 1/(2:ℝ)^n
def approxCoord (n d i : ℕ) := (seq d i:ℝ) / 2^n

theorem coord_error {n d : ℕ} {z : Point} (h : window (cuts z) n d)
    {i : ℕ} (l : i < n+1) : |(z i).val - approxCoord n d i| ≤ width n := by
  have p := h i l
  rw [bound_low,bound_high] at p
  push_cast at p
  unfold approxCoord width
  rw [abs_le]
  constructor <;> field_simp <;> linarith [p.1,p.2]

theorem nonempty (n : ℕ) : (Finset.range (n+1)).Nonempty :=
  ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
def piece (n d : ℕ) (x : Point) (i : ℕ) := |(x i).val - approxCoord n d i| / 2^i
def finiteDist (n d : ℕ) (x : Point) :=
  (Finset.range (n+1)).sup' (nonempty n) (piece n d x)

theorem finite_cont (n d : ℕ) : Continuous (finiteDist n d) := by
  apply Continuous.finset_sup'_apply (f:=fun i x => piece n d x i)
  intro i _
  have u : Continuous (fun x : Point => (x i).val) :=
    continuous_subtype_val.comp (continuous_apply _)
  exact (u.sub continuous_const).abs.div_const _

def component (z x : Point) (i : ℕ) := |(x i).val - (z i).val| / 2^i
theorem piece_bound (z x : Point) (i : ℕ) : component z x i ≤ width i := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le]
  have a := (x i).property
  have b := (z i).property
  constructor <;> linarith [a.1,a.2,b.1,b.2]

theorem piece_le (z x : Point) (i : ℕ) : component z x i ≤ distance z x := by
  apply le_ciSup (f:=component z x)
  refine ⟨1,?_⟩
  rintro _ ⟨j,rfl⟩
  exact (piece_bound _ _ _).trans (div_le_self zero_le_one (one_le_pow₀ (by norm_num)))

theorem piece_error {n d : ℕ} {z : Point} (h : window (cuts z) n d) (x : Point)
    {i : ℕ} (l : i < n+1) : |component z x i - piece n d x i| ≤ width n := by
  unfold component piece
  rw [← sub_div,abs_div,abs_of_pos (show (0:ℝ)<2^i by positivity)]
  apply (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans
  apply (abs_abs_sub_abs_le_abs_sub _ _).trans
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact coord_error h l

theorem dist_error {n d : ℕ} {z : Point} (h : window (cuts z) n d) (x : Point) :
    |distance z x - finiteDist n d x| ≤ width n := by
  rw [abs_sub_le_iff,sub_le_iff_le_add,sub_le_iff_le_add]
  constructor
  · apply ciSup_le
    intro i
    by_cases l : i < n+1
    · have b : piece n d x i ≤ finiteDist n d x :=
        Finset.le_sup' (piece n d x) (Finset.mem_range.mpr l)
      change component z x i ≤ _
      linarith [(abs_le.mp (piece_error h x l)).2]
    have v : width i ≤ width n := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (show n ≤ i by omega))
    have b : piece n d x 0 ≤ finiteDist n d x :=
      Finset.le_sup' (piece n d x) (Finset.mem_range.mpr (Nat.succ_pos _))
    have r : 0 ≤ piece n d x 0 := by unfold piece; positivity
    exact (piece_bound z x i).trans (v.trans (le_add_of_nonneg_right (r.trans b)))
  apply Finset.sup'_le
  intro i hi
  linarith [(abs_le.mp (piece_error h x (Finset.mem_range.mp hi))).1,piece_le z x i]

def boundDist (n d s : ℕ) (x : Point) :=
  finiteDist n d x + if s=0 then width n else -width n

def bumpProbe (n d j s : ℕ) : Probe where
  f x := (clip (2 - 2^j*boundDist n d s x)).val
  cont := continuous_const.max (continuous_const.min
    (continuous_const.sub (continuous_const.mul ((finite_cont n d).add continuous_const))))
  bounded _ := (clip _).property

theorem bump_control {n d : ℕ} {z : Point} (h : window (cuts z) n d) (x : Point)
    (j s : ℕ) :
    (s=0 → (bumpProbe n d j s).f x ≤ bump z j x) ∧
    (s≠0 → bump z j x ≤ (bumpProbe n d j s).f x) := by
  have a := abs_le.mp (dist_error h x)
  have mono (u v : ℝ) (t : u ≤ v) :
      (clip (2 - 2^j*v)).val ≤ (clip (2 - 2^j*u)).val :=
    max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_left t
      (by positivity)) _))
  constructor
  · intro l
    apply mono (distance z x) (boundDist n d s x)
    rw [boundDist,ite_eq_left l]
    linarith [a.2]
  intro l
  apply mono (boundDist n d s x) (distance z x)
  rw [boundDist,ite_eq_right l]
  linarith [a.1]

theorem bump_tendsto {z : Point} {d : ℕ → ℕ} (h : ∀ n, window (cuts z) n (d n))
    (x : Point) (j s : ℕ) :
    Tendsto (fun n => (bumpProbe n (d n) j s).f x) atTop (𝓝 (bump z j x)) := by
  have r : Tendsto width atTop (𝓝 0) := by
    unfold width
    simp only [one_div,← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have k : Tendsto (fun n => finiteDist n (d n) x) atTop (𝓝 (distance z x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ r
    intro n
    rw [Real.norm_eq_abs,abs_sub_comm]
    exact dist_error (h n) x
  have t : Tendsto (fun n => boundDist n (d n) s x) atTop (𝓝 (distance z x)) := by
    by_cases a : s = 0
    · simpa only [boundDist,a,ite_true,add_zero] using k.add r
    simpa only [boundDist,a,ite_false,neg_zero,add_zero] using k.add r.neg
  exact tendsto_const_nhds.max (tendsto_const_nhds.min
    (tendsto_const_nhds.sub (t.const_mul (2^j))))
end
end RR.Laws
