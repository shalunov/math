module
public import SKClonePhysicalWindowEntry

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Classical
namespace SK

def clonePinLeft (t ε : ℝ) := max 0 (t-ε)
def clonePinRight (t ε : ℝ) := min 1 (t+ε)
def clonePinCrop (t ε : ℝ) : Set ℝ := Ioc (clonePinLeft t ε) (clonePinRight t ε)
def clonePinRectangle (u v ε : ℝ) : Set (ℝ×ℝ) :=
  clonePinCrop u ε ×ˢ clonePinCrop v ε

theorem clonePin_crop_clock {t ε : ℝ} (ht : t∈Icc (0:ℝ) 1) (hε : 0<ε) :
    0≤clonePinLeft t ε ∧ clonePinLeft t ε≤t ∧ t≤clonePinRight t ε ∧
    clonePinRight t ε≤1 ∧ clonePinLeft t ε<clonePinRight t ε ∧
    clonePinRight t ε-clonePinLeft t ε≤2*ε := by
  have h₁ : clonePinLeft t ε≤t := max_le ht.1 (sub_le_self _ hε.le)
  have h₂ : t≤clonePinRight t ε := le_min ht.2 (le_add_of_nonneg_right hε.le)
  refine ⟨le_max_left ..,h₁,h₂,min_le_left ..,?_,?_⟩
  · have hL : t-ε<clonePinRight t ε := lt_min (by linarith [ht.2]) (by linarith)
    have hR : 0<clonePinRight t ε := lt_min zero_lt_one (by linarith [ht.1])
    exact max_lt hR hL
  · have hL := le_max_right 0 (t-ε)
    have hR := min_le_right 1 (t+ε)
    dsimp only [clonePinLeft,clonePinRight]
    linarith only [hL,hR]

theorem clone_pin_crop_mass {t ε : ℝ} (ht : t∈Icc (0:ℝ) 1) (hε : 0<ε) :
    0<clock (clonePinCrop t ε) := by
  have h := clonePin_crop_clock ht hε
  unfold clock clonePinCrop
  rw [Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr]
  · rw [Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr h.2.2.2.2.1)
  · exact fun x hx=>⟨h.1.trans_lt hx.1,hx.2.trans h.2.2.2.1⟩

theorem clone_pin_rectangle_meas (u v ε : ℝ) : MeasurableSet (clonePinRectangle u v ε) :=
  measurableSet_Ioc.prod measurableSet_Ioc

theorem clone_pin_rectangle_mass {u v ε : ℝ} (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1)
    (hε : 0<ε) : 0<clock2.real (clonePinRectangle u v ε) := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  unfold clock2 clonePinRectangle
  rw [Measure.prod_prod]
  exact mul_ne_zero (clone_pin_crop_mass hu hε).ne' (clone_pin_crop_mass hv hε).ne'

/-- Every actual pin, including 0 and β, has a true one-sided
physical clock rectangle of positive measure and width ≤2βε. -/
def cloneAutomaticPinEntry {R : Type*} (r s : R) {β u v ε : ℝ}
    (hβ : 0<β) (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) (hε : 0<ε) : ClonePinEntry R := by
  have hU := clonePin_crop_clock hu hε
  have hV := clonePin_crop_clock hv hε
  refine cloneHilbertWindowEntry r s (β:=β)
    (a:=β*clonePinLeft u ε) (b:=β*clonePinRight u ε)
    (c:=β*clonePinLeft v ε) (e:=β*clonePinRight v ε)
    (t:=β*u) (s:=β*v) ?_ ?_ (clone_pin_rectangle_meas u v ε)
    (clone_pin_rectangle_mass hu hv hε) ?_
  · exact ⟨by gcongr; exact hU.2.1,by gcongr; exact hU.2.2.1⟩
  · exact ⟨by gcongr; exact hV.2.1,by gcongr; exact hV.2.2.1⟩
  · intro x hx
    change x.1 ∈ clonePinCrop u ε ∧ x.2 ∈ clonePinCrop v ε at hx
    exact ⟨⟨mul_le_mul_of_nonneg_left hx.1.1.le hβ.le,mul_le_mul_of_nonneg_left hx.1.2 hβ.le⟩,
      ⟨mul_le_mul_of_nonneg_left hx.2.1.le hβ.le,mul_le_mul_of_nonneg_left hx.2.2 hβ.le⟩⟩

theorem clone_automatic_pin_entry_hilbert {n : ℕ} {R : Type*} (r s : R) {β u v ε : ℝ}
    (hβ : 0<β) (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) (hε : 0<ε)
    (p : R→History n) :
    clonePanelSmooth (cloneAutomaticPinEntry r s hβ hu hv hε) p =
      inner ℝ (cloneWindowKern (clone_pin_rectangle_meas u v ε)) (Rblock β (p r) (p s)) := by
  unfold cloneAutomaticPinEntry
  apply clone_physical_window_hilbert

end SK
end
end
#print axioms SK.clonePin_crop_clock
#print axioms SK.clone_pin_rectangle_mass
#print axioms SK.clone_automatic_pin_entry_hilbert
