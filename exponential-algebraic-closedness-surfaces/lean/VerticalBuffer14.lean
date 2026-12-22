module
public import VerticalPower14
public import Triangle14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Geo.VerticalPower14
open EAC.ResultI.Count.HP.Uniform.Exact14 EAC.ResultI.Count.HP.Uniform.Trace14
def affine (s : Option Bool) (t : ℝ) : ℝ := halfOffset s + halfSlope s*t
def vert (r : ℕ) (s : Option Bool) (t : ℝ) : ℝ := (affine s t)^r

theorem affine_inside (s : Option Bool) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 2) :
    affine s t ∈ Ioo (0:ℝ) 1 := by
  rcases s with _|(_|_) <;> simp only [affine,halfSlope,halfOffset,mem_Ioo] <;>
    constructor <;> linarith [ht.1,ht.2]

theorem affine_cover {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ s z, z ∈ Ioo (0:ℝ) 1 ∧ affine s z = t := by
  obtain ⟨s,v,hv,hs⟩ := shrink_cover (u := fun _ => t) (fun _ => ht)
  exact ⟨s 0,v 0,hv 0,congrFun hs 0⟩

theorem vert_cover {r : ℕ} (hr : 0 < r) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ s z, z ∈ Ioo (0:ℝ) 1 ∧ vert r s z = t := by
  obtain ⟨a,ha,ea⟩ := power_onto hr ht
  obtain ⟨s,z,hz,ez⟩ := affine_cover ha
  exact ⟨s,z,hz,by rw [vert,ez,ea]⟩

theorem vert_inside {r : ℕ} (hr : 0 < r) (s : Option Bool) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 2) :
    vert r s t ∈ Ioo (0:ℝ) 1 := pow_open hr (affine_inside s ht)

/-- Reopen a doubled buffer using exactly three overlapping extensions
whose unit interiors collectively hit the entire old unit interval. -/
theorem restore {r C : ℕ} {H : ℝ → ℝ → ℝ}
    (h : ∀ x ∈ Ioo (0:ℝ) 2, ∀ j ≤ r, ∀ t ∈ Ioo (0:ℝ) 1,
      |iteratedDeriv j (fun z => H x (z^r)) t| ≤ C) :
    ∀ (s : Option Bool) x, x ∈ Ioo (0:ℝ) 2 → ∀ j ≤ r, ∀ t ∈ Ioo (0:ℝ) 2,
        |iteratedDeriv j (fun z => H x (vert r s z)) t| ≤ C := by
  intro s x hx j hj t ht
  have he := iter_affine j (fun z => H x (z^r)) (halfOffset s) (halfSlope s) t
  change iteratedDeriv j (fun z => H x (vert r s z)) t =
    (halfSlope s)^j * iteratedDeriv j (fun z => H x (z^r)) (affine s t) at he
  rw [he,abs_mul,abs_pow]
  have hs : |halfSlope s| ≤ 1 := by rcases s with _|(_|_) <;> norm_num [halfSlope]
  have hp := pow_le_one₀ (abs_nonneg _) hs (n:=j)
  exact (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans_eq (one_mul _) |>.trans
    (h x hx j hj _ (affine_inside s ht))

/-- The pure vertical bound survives on the whole doubled square and the
horizontal derivative is transported exactly, with no cross term. -/
theorem retained_horizontal {r : ℕ} {B : ℝ} {H : ℝ → ℝ → ℝ} (hr : 0 < r)
    (h : ∀ t ∈ Ioo (0:ℝ) 1, ∀ x ∈ Ioo (0:ℝ) 2, |deriv (fun z => H z t) x| ≤ B)
    (s : Option Bool) {x t : ℝ} (hx : x ∈ Ioo (0:ℝ) 2) (ht : t ∈ Ioo (0:ℝ) 2) :
    |deriv (fun z => H z (vert r s t)) x| ≤ B := h _ (vert_inside hr s ht) x hx

end EAC.ResultI.Count.HP.Geo.VerticalPower14
