module
public import SKTapeVariation

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}

abbrev Cell (m : ℕ) := Fin (2^m)
def widthD (β : ℝ) (m : ℕ) := β / 2^m
def node (β : ℝ) (m i : ℕ) := (i:ℝ) * widthD β m
def lo (β : ℝ) {m : ℕ} (i : Cell m) := node β m i
def hi (β : ℝ) {m : ℕ} (i : Cell m) := node β m (i.val+1)
def box (β : ℝ) {m : ℕ} (i : Cell m) := Icc (lo β i) (hi β i)
def unitPos (β : ℝ) {m : ℕ} (i : Cell m) (t : ℝ) := (t-lo β i) / widthD β m

variable {β : ℝ} {m : ℕ}

theorem widthD_pos (hb : 0 < β) (m : ℕ) : 0 < widthD β m := by unfold widthD;positivity

theorem widthD_limit (β : ℝ) : Tendsto (widthD β) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))

theorem node_top (β : ℝ) (m : ℕ) : node β m (2^m) = β := by
  unfold node widthD;push_cast;field_simp

theorem node_mono (hb : 0 < β) (m : ℕ) : Monotone (node β m) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (widthD_pos hb m).le

theorem endpoints (hb : 0 < β) (i : Cell m) :
    0 ≤ lo β i ∧ lo β i < hi β i ∧ hi β i ≤ β := by
  have v := widthD_pos hb m
  refine ⟨mul_nonneg (Nat.cast_nonneg _) v.le,
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self _)) v,?_⟩
  exact (node_mono hb m (show i.val+1 ≤ 2^m from i.isLt)).trans_eq (node_top β m)

theorem box_arc (hb : 0 < β) (i : Cell m) :
    PhysicalArc β (Ioc (lo β i) (hi β i)) (widthD β m) := by
  obtain ⟨a,b,c⟩ := endpoints hb i
  have e := direct_arc a b.le c measurableSet_Ioc Ioo_subset_Ioc_self Ioc_subset_Icc_self
  rwa [show hi β i - lo β i = widthD β m by unfold hi lo node;push_cast;ring] at e

theorem in_box {t : ℝ} (hb : 0 < β) {i : Cell m} (ht : t ∈ box β i) :
    unitPos β i t ∈ Set.Icc (0:ℝ) 1 := by
  have p := widthD_pos hb m
  refine ⟨div_nonneg (sub_nonneg.mpr ht.1) p.le,(div_le_one p).mpr ?_⟩
  exact (sub_le_sub ht.2 (le_refl (lo β i))).trans_eq (by unfold hi lo node;push_cast;ring)

theorem box_cover (β : ℝ) (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 β) : ∃ i : Cell m, t ∈ box β i := by
  have e (k : ℕ) (hk : 0 < k) (h : t ≤ node β m k) :
      ∃ i : ℕ, i < k ∧ node β m i ≤ t ∧ t ≤ node β m (i+1) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases w : node β m k ≤ t
      · exact ⟨k,Nat.lt_succ_self _,w,h⟩
      have a : k ≠ 0 := by
        intro eq;subst k;exact w (by simpa [node] using ht.1)
      obtain ⟨i,j,b,c⟩ := ih (Nat.pos_of_ne_zero a) (le_of_not_ge w)
      exact ⟨i,by omega,b,c⟩
  obtain ⟨i,j,a,b⟩ := e (2^m) (by positivity) (by rw [node_top];exact ht.2)
  exact ⟨⟨i,j⟩,a,b⟩

-- REPORTS
end SK
end
end
#check SK.widthD_pos
#print axioms SK.widthD_pos
#check SK.widthD_limit
#print axioms SK.widthD_limit
#check SK.node_top
#print axioms SK.node_top
#check SK.node_mono
#print axioms SK.node_mono
#check SK.endpoints
#print axioms SK.endpoints
#check SK.box_arc
#print axioms SK.box_arc
#check SK.in_box
#print axioms SK.in_box
#check SK.box_cover
#print axioms SK.box_cover
