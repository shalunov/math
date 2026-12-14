module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

/-!
# Geometry and area of parallel plates

Use two coordinates of real sequence Hilbert space for the common plane
and the rest for mutually orthogonal offsets. A clipped rectangle records
the footprint seen through a ball. An oversized child meeting the ball is
isolated by its fresh coordinate; smaller children are charged to their
projected footprints. Area here is Mathlib's diameter-squared measure.
-/

@[expose] public section

noncomputable section
open scoped RealInnerProductSpace lp ENNReal BigOperators
open MeasureTheory Set Finset
namespace FlatDisks

set_option maxHeartbeats 800000

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- All stages and the final set live in the same real Hilbert space. -/
abbrev Space := ↥(ℓ²(ℕ, ℝ))

scoped instance spaceMeasurable : MeasurableSpace Space := borel Space
scoped instance spaceBorel : BorelSpace Space := ⟨rfl⟩

def coord (u : Space) (i : ℕ) : ℝ := u i
def pt (x y : ℝ) : Space := lp.single 2 0 x + lp.single 2 1 y
def axis (k : ℕ) : Space := lp.single 2 (k+2) 1
def sim (a : Space) (s : ℝ) (u : Space) : Space := a + s • u

@[simp] theorem coord_add (u v : Space) (i : ℕ) :
    coord (u+v) i = coord u i + coord v i := rfl

@[simp] theorem coord_sub (u v : Space) (i : ℕ) :
    coord (u-v) i = coord u i - coord v i := rfl

@[simp] theorem coord_smul (u : Space) (r : ℝ) (i : ℕ) :
    coord (r • u) i = r * coord u i := rfl

@[simp] theorem coord_zero (i : ℕ) : coord 0 i = 0 := rfl
@[simp] theorem coord_sim (u v : Space) (r : ℝ) (i : ℕ) :
    coord (sim u r v) i = coord u i + r * coord v i := rfl

@[simp] theorem pt_x (x y : ℝ) : coord (pt x y) 0 = x := by
  simp [coord, pt, lp.single_apply]

@[simp] theorem pt_y (x y : ℝ) : coord (pt x y) 1 = y := by
  simp [coord, pt, lp.single_apply]

@[simp] theorem pt_tail (x y : ℝ) (i : ℕ) : coord (pt x y) (i+2) = 0 := by
  simp [coord, pt, lp.single_apply]

@[simp] theorem axis_x (i : ℕ) : coord (axis i) 0 = 0 := by
  simp [coord,axis,lp.single_apply]

@[simp] theorem axis_y (i : ℕ) : coord (axis i) 1 = 0 := by
  simp [coord,axis,lp.single_apply]

@[simp] theorem axis_tail (i : ℕ) : coord (axis i) (i+2) = 1 := by
  simp [coord, axis, lp.single_apply]

theorem axis_off {i k : ℕ} (h : k ≠ i) : coord (axis i) (k+2) = 0 := by
  simp [coord, axis, lp.single_apply,Pi.single_eq_of_ne (show k+2 ≠ i+2 by omega)]

@[simp] theorem norm_axis (k : ℕ) : ‖axis k‖ = 1 := by
  rw [axis,lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  exact norm_one

theorem coord_le (u : Space) (k : ℕ) : |coord u k| ≤ ‖u‖ :=
  (Real.norm_eq_abs _).symm.le.trans (lp.norm_apply_le_norm (by norm_num) u k)

theorem coord_sub_le (u v : Space) (k : ℕ) : |coord u k - coord v k| ≤ ‖u-v‖ :=
  coord_le (u-v) k

theorem coord_dist (u v : Space) (k : ℕ) : |coord u k - coord v k| ≤ dist u v :=
  (coord_sub_le u v k).trans (dist_eq_norm ..).symm.le

@[simp] theorem pt_zero : pt 0 0 = 0 := by simp [pt]
theorem pt_add (x y x' y' : ℝ) :
    pt (x+x') (y+y') = pt x y + pt x' y' := by
  simp only [pt, lp.single_add]
  abel

theorem pt_mul (r x y : ℝ) : pt (r*x) (r*y) = r • pt x y := by
  unfold pt
  rw [smul_add,←lp.single_smul,←lp.single_smul]
  rfl

theorem pt_sub (x y x' y' : ℝ) :
    pt x y - pt x' y' = pt (x-x') (y-y') := by
  simp only [pt,lp.single_sub]
  abel

theorem norm_pt_le (x y : ℝ) : ‖pt x y‖ ≤ |x|+|y| := by
  unfold pt
  refine (norm_add_le ..).trans ?_
  rw [lp.norm_single (by norm_num : (0:ℝ≥0∞)<2),
    lp.norm_single (by norm_num : (0:ℝ≥0∞)<2)]
  exact le_rfl

theorem dist_pt_le (x y x' y' : ℝ) :
    dist (pt x y) (pt x' y') ≤ |x-x'| + |y-y'| := by
  rw [dist_eq_norm,pt_sub]
  exact norm_pt_le ..

@[simp] theorem pt_hor (x x' y : ℝ) :
    ‖pt x y - pt x' y‖ = |x-x'| := by
  rw [pt_sub,sub_self,pt,lp.single_zero,add_zero,
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  rfl

@[simp] theorem pt_ver (x y y' : ℝ) :
    ‖pt x y - pt x y'‖ = |y-y'| := by
  rw [pt_sub,sub_self,pt,lp.single_zero,zero_add,
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  rfl

/-- Fixed common direction of the disks. -/
def plane : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] Space where
  toFun u := pt (u 0) (u 1)
  map_add' u v := pt_add _ _ _ _
  map_smul' r u := pt_mul _ _ _
  norm_map' u := by
    change ‖pt (u 0) (u 1)‖ = ‖u‖
    rw [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.symm,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [pt, sq]
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜:=ℝ),
      lp.norm_single (by norm_num : (0:ℝ≥0∞)<2),
      lp.norm_single (by norm_num : (0:ℝ≥0∞)<2)]
    simp [lp.inner_single_left, lp.single_apply]

theorem sim_dist (a u v : Space) {s : ℝ} (hs : 0 ≤ s) :
    dist (sim a s u) (sim a s v) = s * dist u v := by
  rw [sim,sim,dist_add_left,dist_smul₀,Real.norm_of_nonneg hs]

theorem sim_lip (a : Space) {s : ℝ} (hs : 0 ≤ s) :
    LipschitzWith s.toNNReal (sim a s) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [sim_dist _ _ _ hs,Real.coe_toNNReal s hs]

theorem sim_pt (a : Space) (x y s u v : ℝ) :
    sim (a+pt x y) s (pt u v) = a + pt (x+s*u) (y+s*v) := by
  rw [sim,pt_add,pt_mul,add_assoc]

def unSim (a : Space) (s : ℝ) (u : Space) : Space := s⁻¹ • (u-a)

theorem sim_unSim (a u : Space) {s : ℝ} (hs : 0 < s) : sim a s (unSim a s u) = u := by
  rw [sim,unSim,smul_inv_smul₀ hs.ne',add_sub_cancel]

theorem coord_unSim (a : Space) (s : ℝ) (u : Space) (k : ℕ) :
    coord (unSim a s u) k = (coord u k - coord a k)/s := by
  rw [unSim,coord_smul,coord_sub,inv_mul_eq_div]

def Disk (A : Set Space) (x : Space) (r : ℝ) : Prop :=
  ∃ z : Space, ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ r/20 →
    z + plane v ∈ A ∩ Metric.closedBall x r

theorem Disk.mono {A B : Set Space} {x : Space} {r : ℝ} (h : Disk A x r) (hAB : A ⊆ B) :
    Disk B x r := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,fun v hv => ⟨hAB (hz v hv).1,(hz v hv).2⟩⟩

theorem Disk.lift {A : Set Space} {x : Space} {r s : ℝ} (a : Space) (hs : 0 < s)
    (h : Disk A x (r/s)) : Disk (sim a s '' A) (sim a s x) r := by
  obtain ⟨z,hz⟩ := h
  refine ⟨sim a s z,fun v hv => ?_⟩
  have hn : ‖s⁻¹ • v‖ ≤ r/s/20 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),inv_mul_eq_div,div_right_comm]
    exact div_le_div_of_nonneg_right hv hs.le
  have hh := hz (s⁻¹ • v) hn
  have eq : sim a s z + plane v = sim a s (z + plane (s⁻¹ • v)) := by
    rw [sim,sim,map_smul,smul_add,smul_inv_smul₀ hs.ne',add_assoc]
  rw [eq]
  refine ⟨Set.mem_image_of_mem _ hh.1, Metric.mem_closedBall.mpr ?_⟩
  rw [sim_dist _ _ _ hs.le,mul_comm]
  exact (le_div_iff₀ hs).mp (Metric.mem_closedBall.mp hh.2)

/-- Closed axis-parallel rectangles in the base plane. -/
def plate (W H : ℝ) : Set Space :=
  {u | ∃ x ∈ Icc 0 W, ∃ y ∈ Icc 0 H, pt x y = u}

def sheet (a : Space) (W H : ℝ) : Set Space :=
  (fun u => a+u) '' plate W H

theorem pt_plate {x y W H : ℝ} (hx : x ∈ Icc 0 W) (hy : y ∈ Icc 0 H) :
    pt x y ∈ plate W H := ⟨x,hx,y,hy,rfl⟩

theorem pt_sheet (a : Space) {x y W H : ℝ} (hx : x ∈ Icc 0 W) (hy : y ∈ Icc 0 H) :
    a + pt x y ∈ sheet a W H := Set.mem_image_of_mem _ (pt_plate hx hy)

theorem interval_disk {x W r : ℝ} (hx : x ∈ Icc 0 W) (hr : 0 < r) (hw : r/10 ≤ W) :
    ∃ z : ℝ, ∀ t : ℝ, |t| ≤ r/20 → z+t ∈ Icc 0 W ∧ |z+t-x| ≤ r/10 := by
  rcases le_or_gt x (r/20) with h|h
  · refine ⟨r/20, fun t ht => ?_⟩
    rw [abs_le] at ht ⊢
    exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,
      by constructor <;> linarith [ht.1,ht.2,hx.1]⟩
  rcases le_or_gt x (W-r/20) with h'|h'
  · refine ⟨x, fun t ht => ?_⟩
    rw [abs_le] at ht
    simp only [add_sub_cancel_left, abs_le]
    exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,
      by constructor <;> linarith [ht.1,ht.2]⟩
  refine ⟨W-r/20, fun t ht => ?_⟩
  rw [abs_le] at ht
  exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,
    by rw [abs_le]; constructor <;> linarith [ht.1,ht.2,hx.2]⟩

theorem sheet_disk {W H r : ℝ} {u x a : Space} {A : Set Space}
    (h : u ∈ sheet a W H) (hA : sheet a W H ⊆ A) (hux : dist u x ≤ r/2)
    (hr : 0 < r) (hw : r/10 ≤ W) (hh : r/10 ≤ H) : Disk A x r := by
  obtain ⟨_,⟨b,hb,c,hc,rfl⟩,rfl⟩ := h
  obtain ⟨p,hp⟩ := interval_disk hb hr hw
  obtain ⟨q,hq⟩ := interval_disk hc hr hh
  refine ⟨a + pt p q, fun v hv => ?_⟩
  have he (i : Fin 2) : |v i| ≤ r/20 := by
    rw [←Real.norm_eq_abs]
    exact (PiLp.norm_apply_le v i).trans hv
  obtain ⟨hb',hd⟩ := hp _ (he 0)
  obtain ⟨hc',hd'⟩ := hq _ (he 1)
  rw [show plane v = pt (v 0) (v 1) from rfl, add_assoc,←pt_add]
  refine ⟨hA (pt_sheet a hb' hc'), Metric.mem_closedBall.mpr ?_⟩
  refine (dist_triangle _ (a + pt b c) x).trans ?_
  rw [dist_add_left]
  linarith only [hux, hd, hd', hr, dist_pt_le (p+v 0) (q+v 1) b c]

/-- Length of a closed interval clipped to a window of radius r. -/
def clip (x w z r : ℝ) : ℝ := max 0 (min (x+w) (z+r) - max x (z-r))

theorem clip_nonneg (x w z r : ℝ) : 0 ≤ clip x w z r := le_max_left _ _

theorem clip_le {w : ℝ} (x z r : ℝ) (hw : 0 ≤ w) : clip x w z r ≤ w := by
  apply max_le hw
  linarith [min_le_left (x+w) (z+r),le_max_left x (z-r)]

theorem clip_window (x w z : ℝ) {r : ℝ} (hr : 0 ≤ r) : clip x w z r ≤ 2*r := by
  apply max_le (by positivity)
  linarith [min_le_right (x+w) (z+r),le_max_right x (z-r)]

theorem clip_mono {w w' r r' : ℝ} (x z : ℝ) (hw : w ≤ w') (hr : r ≤ r') :
    clip x w z r ≤ clip x w' z r' := by
  unfold clip
  gcongr

theorem clip_inside {x w x' w' r r' : ℝ} (z : ℝ) (h : x' ≤ x) (h' : x+w ≤ x'+w')
    (hr : r ≤ r') : clip x w z r ≤ clip x' w' z r' := by
  unfold clip
  exact max_le_max le_rfl (sub_le_sub
    (min_le_min h' (add_le_add_right hr _)) (max_le_max h (sub_le_sub_left hr _)))

theorem clip_band {w : ℝ} (x z r : ℝ) (hw : 0 ≤ w) :
    64*clip x w z r ≤ clip x (64*w) z (r+64*w) := by
  rcases (clip_nonneg x w z r).eq_or_lt with h|h
  · rw [←h,mul_zero]
    exact clip_nonneg ..
  have e := (lt_max_iff.mp h).resolve_left (lt_irrefl 0)
  have h1 : x+64*w ≤ z+(r+64*w) := by
    linarith [le_max_left x (z-r),min_le_right (x+w) (z+r)]
  have h2 : z-(r+64*w) ≤ x := by
    linarith [le_max_right x (z-r),min_le_left (x+w) (z+r)]
  have eq : clip x (64*w) z (r+64*w) = 64*w := by
    unfold clip
    rw [min_eq_left h1,max_eq_left h2, add_sub_cancel_left,max_eq_right (by positivity)]
  rw [eq]
  exact mul_le_mul_of_nonneg_left (clip_le _ _ _ hw) (by norm_num)

/-- A cumulative expression permits exact telescoping, including boundary tiles. -/
theorem clip_diff {w r : ℝ} (x z : ℝ) (hw : 0 ≤ w) (hr : 0 ≤ r) :
    clip x w z r = max (z-r) (min (x+w) (z+r)) - max (z-r) (min x (z+r)) := by
  unfold clip
  rcases le_total x (z-r) with h|h
  · rw [max_eq_right h,min_eq_left (by linarith : x ≤ z+r),max_eq_left h]
    rw [←max_sub_sub_right,sub_self]
  rcases le_total (z+r) x with h'|h'
  · rw [max_eq_left h,min_eq_right (by linarith : z+r ≤ x+w),min_eq_right h',sub_self]
    exact max_eq_left (sub_nonpos.mpr h')
  rw [max_eq_left h,min_eq_left h',max_eq_right h,
    max_eq_right (h.trans (le_min (by linarith) h')),
    max_eq_right (sub_nonneg.mpr (le_min (by linarith) h'))]

theorem clip_tiles {n : ℕ} {w W r : ℝ} (x z : ℝ) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (hn : W = n*w) : (∑ i : Fin n, clip (x+i.val*w) w z r) = clip x W z r := by
  let g (i : ℕ) := max (z-r) (min (x+i*w) (z+r))
  have sub (i : ℕ) : clip (x+i*w) w z r = g (i+1)-g i := by
    rw [clip_diff _ _ hw hr]
    simp only [g, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
  rw [Fin.sum_univ_eq_sum_range (fun i => clip (x+i*w) w z r)]
  simp_rw [sub]
  rw [sum_range_sub g, clip_diff _ _ (by rw [hn]; positivity) hr, hn]
  simp [g]

theorem clip_scale {s : ℝ} (x w z r d : ℝ) (hs : 0 < s) :
    s * clip 0 w ((z-x)/s) (r/s+d) = clip x (s*w) z (r+s*d) := by
  unfold clip
  rw [mul_max_of_nonneg _ _ hs.le, mul_zero, mul_sub, mul_min_of_nonneg _ _ hs.le,
    mul_max_of_nonneg _ _ hs.le, mul_zero, zero_add,
    mul_add,mul_sub,mul_add,mul_div_cancel₀ _ hs.ne',mul_div_cancel₀ _ hs.ne']
  have hl := min_sub_sub_right (x+s*w) (z+(r+s*d)) x
  have hu := max_sub_sub_right x (z-(r+s*d)) x
  rw [add_sub_cancel_left,show z+(r+s*d)-x = z-x+(r+s*d) by ring] at hl
  rw [sub_self,show z-(r+s*d)-x = z-x-(r+s*d) by ring] at hu
  rw [hl,hu,sub_sub_sub_cancel_right]

def box (z : Space) (r : ℝ) : Set Space :=
  {u | |coord u 0 - coord z 0| ≤ r ∧ |coord u 1 - coord z 1| ≤ r}

theorem ball_box (z : Space) (r : ℝ) : Metric.closedBall z r ⊆ box z r :=
  fun u hu => ⟨(coord_dist u z 0).trans (Metric.mem_closedBall.mp hu),
    (coord_dist u z 1).trans (Metric.mem_closedBall.mp hu)⟩

def patch (x y w h : ℝ) (z : Space) (r : ℝ) : ℝ :=
  clip x w (coord z 0) r * clip y h (coord z 1) r

theorem patch_nonneg (x y w h : ℝ) (z : Space) (r : ℝ) :
    0 ≤ patch x y w h z r := mul_nonneg (clip_nonneg ..) (clip_nonneg ..)

theorem patch_window (x y w h : ℝ) (z : Space) {r : ℝ} (hr : 0 ≤ r) :
    patch x y w h z r ≤ (2*r)^2 := by
  rw [sq]
  exact mul_le_mul (clip_window _ _ _ hr) (clip_window _ _ _ hr)
    (clip_nonneg ..) (by positivity)

theorem patch_mono {w w' h h' r r' : ℝ} (x y : ℝ) (z : Space)
    (hw : w ≤ w') (hh : h ≤ h') (hr : r ≤ r') :
    patch x y w h z r ≤ patch x y w' h' z r' :=
  mul_le_mul (clip_mono _ _ hw hr) (clip_mono _ _ hh hr) (clip_nonneg ..) (clip_nonneg ..)

theorem patch_scale {s : ℝ} (a z : Space) (w h r d : ℝ) (hs : 0 < s) :
    s^2 * patch 0 0 w h (unSim a s z) (r/s+d) =
      patch (coord a 0) (coord a 1) (s*w) (s*h) z (r+s*d) := by
  unfold patch
  rw [sq, mul_mul_mul_comm, coord_unSim, coord_unSim, clip_scale _ _ _ _ _ hs,
    clip_scale _ _ _ _ _ hs]

theorem box_unSim {s r : ℝ} {u a z : Space} (hs : 0 < s) (h : sim a s u ∈ box z r) :
    u ∈ box (unSim a s z) (r/s) := by
  have eq (k : ℕ) : coord u k - coord (unSim a s z) k =
      (coord (sim a s u) k - coord z k)/s := by
    rw [coord_unSim,coord_sim]; field_simp; ring
  change |_ - _| ≤ _ ∧ |_ - _| ≤ _
  rw [eq,eq,abs_div,abs_div,abs_of_pos hs]
  exact ⟨div_le_div_of_nonneg_right h.1 hs.le,div_le_div_of_nonneg_right h.2 hs.le⟩

/-- An area budget, with all bookkeeping done in the reals. -/
structure Area (A : Set Space) (t : ℝ) : Prop where
  pos : 0 ≤ t
  bound : μH[2] A ≤ ENNReal.ofReal t

namespace Area
variable {A B : Set Space} {t u : ℝ}

theorem mono (h : Area A t) (hB : B ⊆ A) : Area B t :=
  ⟨h.pos, (measure_mono hB).trans h.bound⟩

theorem increase (h : Area A t) (hut : t ≤ u) : Area A u :=
  ⟨h.pos.trans hut, h.bound.trans (ENNReal.ofReal_le_ofReal hut)⟩

theorem union (h : Area A t) (h' : Area B u) : Area (A ∪ B) (t+u) := by
  refine ⟨add_nonneg h.pos h'.pos,(measure_union_le A B).trans ?_⟩
  rw [ENNReal.ofReal_add h.pos h'.pos]
  exact add_le_add h.bound h'.bound

theorem finite {ι : Type} [Fintype ι] {F : ι → Set Space} {f : ι → ℝ}
    (h : ∀ i, Area (F i) (f i)) : Area (⋃ i, F i) (∑ i, f i) := by
  have hp : ∀ i ∈ Finset.univ, 0 ≤ f i := fun i _ => (h i).pos
  refine ⟨sum_nonneg hp,(measure_iUnion_fintype_le _ F).trans ?_⟩
  rw [ENNReal.ofReal_sum_of_nonneg hp]
  exact Finset.sum_le_sum fun i _ => (h i).bound

theorem empty (ht : 0 ≤ t) : Area ∅ t :=
  ⟨ht,by simp⟩

theorem lip {X : Type} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → Space} {s : Set X} {c : ℝ} (hc : 0 ≤ c)
    (hf : LipschitzWith c.toNNReal f) (ht : 0 ≤ t) (hh : μH[2] s ≤ ENNReal.ofReal t) :
    Area (f '' s) (c^2*t) := by
  refine ⟨mul_nonneg (sq_nonneg _) ht,
    (hf.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 2) _).trans ?_⟩
  rw [ENNReal.rpow_two, ENNReal.coe_nnreal_eq, Real.coe_toNNReal c hc,
      ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hc]
  exact mul_le_mul_right hh _

theorem image {s : ℝ} (h : Area A t) (a : Space) (hs : 0 < s) :
    Area (sim a s '' A) (s^2*t) := lip hs.le (sim_lip a hs.le) h.pos h.bound

theorem image_box {a z : Space} {s r : ℝ} (hs : 0 < s)
    (h : Area (A ∩ box (unSim a s z) (r/s)) t) :
    Area ((sim a s '' A) ∩ box z r) (s^2*t) := by
  apply (h.image a hs).mono
  rintro _ ⟨⟨u,hu,rfl⟩,hb⟩
  exact ⟨u,⟨hu,box_unSim hs hb⟩,rfl⟩

theorem image_ball {a z : Space} {s r C : ℝ} (hs : 0 < s)
    (h : Area (A ∩ Metric.closedBall (unSim a s z) (r/s)) (C*(r/s)^2)) :
    Area ((sim a s '' A) ∩ Metric.closedBall z r) (C*r^2) := by
  refine ((h.image a hs).mono ?_).increase (le_of_eq (by field_simp))
  rintro _ ⟨⟨u,hu,rfl⟩,hb⟩
  refine ⟨u,⟨hu,Metric.mem_closedBall.mpr ?_⟩,rfl⟩
  rw [le_div_iff₀ hs,mul_comm, ←sim_dist a _ _ hs.le, sim_unSim _ _ hs]
  exact Metric.mem_closedBall.mp hb

end Area

def tileMap (a : Space) (p : ℝ × ℝ) : Space := a + pt p.1 p.2

theorem tile_lip (a : Space) : LipschitzWith (2:ℝ).toNNReal (tileMap a) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [tileMap,tileMap,dist_add_left,Prod.dist_eq,Real.dist_eq,Real.dist_eq,
    Real.coe_toNNReal _ (by norm_num)]
  refine (dist_pt_le ..).trans ?_
  linarith only [le_max_left |u.1-v.1| |u.2-v.2|,le_max_right |u.1-v.1| |u.2-v.2|]

theorem sheet_image (a : Space) (w h : ℝ) :
    sheet a w h = tileMap a '' (Icc 0 w ×ˢ Icc 0 h) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
    exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
  rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
  exact pt_sheet a hx hy

theorem compact_sheet (a : Space) (w h : ℝ) : IsCompact (sheet a w h) := by
  rw [sheet_image]
  exact (isCompact_Icc.prod isCompact_Icc).image (tile_lip a).continuous

@[simp] theorem zero_sheet (w h : ℝ) : sheet 0 w h = plate w h := by simp [sheet]
theorem compact_plate (w h : ℝ) : IsCompact (plate w h) := by
  simpa using compact_sheet 0 w h

theorem tile_area (a : Space) (x y u v : ℝ) :
    Area (tileMap a '' (Icc x u ×ˢ Icc y v)) (4*(max 0 (u-x)*max 0 (v-y))) := by
  have eq : (2 : ℝ)^2 = 4 := by norm_num
  rw [← eq]
  refine Area.lip (by norm_num) (tile_lip a)
    (mul_nonneg (le_max_left ..) (le_max_left ..)) ?_
  rw [hausdorffMeasure_prod_real, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc,Real.volume_Icc, ENNReal.ofReal_mul (le_max_left ..),
    ENNReal.ofReal_max, ENNReal.ofReal_max]
  simp

theorem clip_eq (x w z r : ℝ) :
    clip x w z r = max 0 (min w (z+r-x) - max 0 (z-r-x)) := by
  unfold clip
  have h := min_sub_sub_right (x+w) (z+r) x
  have h' := max_sub_sub_right x (z-r) x
  rw [add_sub_cancel_left] at h
  rw [sub_self] at h'
  rw [h,h',sub_sub_sub_cancel_right]

theorem clip_mem {x u w z r : ℝ} (hu : u ∈ Icc 0 w) (he : |x+u-z| ≤ r) :
    u ∈ Icc (max 0 (z-r-x)) (min w (z+r-x)) := by
  rw [abs_le] at he
  exact ⟨max_le hu.1 (by linarith), le_min hu.2 (by linarith)⟩

theorem sheet_area (a z : Space) (w h r : ℝ) :
    Area (sheet a w h ∩ box z r)
      (4*patch (coord a 0) (coord a 1) w h z r) := by
  rw [patch,clip_eq,clip_eq]
  apply (tile_area ..).mono
  rintro _ ⟨⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩,hb⟩
  simp only [box,Set.mem_ofPred_eq,coord_add,pt_x,pt_y] at hb
  exact ⟨(x,y),⟨clip_mem hx hb.1,clip_mem hy hb.2⟩,rfl⟩

theorem sheet_ball (a z : Space) (w h : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Area (sheet a w h ∩ Metric.closedBall z r) (16*r^2) := by
  apply ((sheet_area a z w h r).mono
    (Set.inter_subset_inter_right _ (ball_box z r))).increase
  linarith only [patch_window (coord a 0) (coord a 1) w h z hr]

/-- A fresh infinite supply of orthogonal directions.  Direction k is
coordinate k+2 so it never interferes with the distinguished plane. -/
abbrev Supply := ℕ ↪ ℕ

/-- A tower omits its unshifted bottom; every point has a normal witness
of size one.  The two projection estimates have different error radii. -/
structure Tower (W H V : ℝ) (q : Supply) (A : Set Space) : Prop where
  compact : IsCompact A
  foot : ∀ u ∈ A, coord u 0 ∈ Icc 0 W ∧ coord u 1 ∈ Icc 0 H
  tail : ∀ u ∈ A, dist u (pt (coord u 0) (coord u 1)) ≤ 2
  supported : ∀ u ∈ A, ∀ k ∉ Set.range q, coord u (k+2) = 0
  high : ∀ u ∈ A, ∃ k ∈ Set.range q, coord u (k+2) = 1
  disk : ∀ u ∈ A, ∀ r : ℝ, 0 < r → r ≤ 10 → Disk A u r
  localBound : ∀ z : Space, ∀ r : ℝ, 0 < r → Area (A ∩ Metric.closedBall z r) (10000*r^2)
  small : ∀ z : Space, ∀ r : ℝ, 0 < r →
    Area (A ∩ box z r) (20*patch 0 0 W H z (r+1))
  sparse : ∀ z : Space, ∀ r : ℝ, 0 < r →
    Area (A ∩ box z r) (patch 0 0 W H z (r+(1+64*V)))

theorem tower_empty (W H V : ℝ) (q : Supply) : Tower W H V q ∅ := by
  refine ⟨isCompact_empty,by simp,by simp,by simp,by simp,by simp,?_,?_,?_⟩
  · intro z r _
    rw [Set.empty_inter]
    exact Area.empty (by positivity)
  · intro z r _
    rw [Set.empty_inter]
    exact Area.empty (mul_nonneg (by norm_num) (patch_nonneg ..))
  · intro z r _
    rw [Set.empty_inter]
    exact Area.empty (patch_nonneg ..)

/-- A tower scaled and attached to a parent. -/
structure Piece where
  a : Space
  s : ℝ
  W : ℝ
  H : ℝ
  V : ℝ
  q : Supply
  A : Set Space
  pos : 0 < s
  good : Tower W H V q A

namespace Piece
variable (P : Piece)

def body : Set Space := sim P.a P.s '' P.A
def base : Set Space := sim P.a P.s '' plate P.W P.H
def mass (z : Space) (r : ℝ) : ℝ :=
  patch (coord P.a 0) (coord P.a 1) (P.s*P.W) (P.s*P.H) z r

theorem compact : IsCompact P.body :=
  P.good.compact.image (sim_lip P.a P.pos.le).continuous

theorem near {u : Space} (hu : u ∈ P.body) : ∃ v ∈ P.base, dist u v ≤ 2*P.s := by
  obtain ⟨w,hw,rfl⟩ := hu
  have hh := P.good.foot w hw
  refine ⟨_,Set.mem_image_of_mem _ (pt_plate hh.1 hh.2),?_⟩
  rw [sim_dist _ _ _ P.pos.le,mul_comm]
  exact mul_le_mul_of_nonneg_right (P.good.tail w hw) P.pos.le

theorem down {u : Space} (hu : u ∈ P.body) :
    ∃ v ∈ P.base, coord v 0 = coord u 0 ∧ coord v 1 = coord u 1 ∧ dist u v ≤ 2*P.s := by
  obtain ⟨w,hw,rfl⟩ := hu
  have hh := P.good.foot w hw
  refine ⟨_,Set.mem_image_of_mem _ (pt_plate hh.1 hh.2),by simp,by simp,?_⟩
  rw [sim_dist _ _ _ P.pos.le,mul_comm]
  exact mul_le_mul_of_nonneg_right (P.good.tail w hw) P.pos.le

theorem small (z : Space) {r : ℝ} (hr : 0 < r) :
    Area (P.body ∩ box z r) (20 * P.mass z (r+P.s)) := by
  have hh := Area.image_box (r:=r) (z:=z) (a:=P.a) P.pos
    (P.good.small (unSim P.a P.s z) _ (div_pos hr P.pos))
  rw [mul_left_comm,patch_scale _ _ _ _ _ _ P.pos,mul_one] at hh
  exact hh

theorem sparse (z : Space) {r : ℝ} (hr : 0 < r) :
    Area (P.body ∩ box z r) (P.mass z (r+P.s*(1+64*P.V))) := by
  have hh := Area.image_box (r:=r) (z:=z) (a:=P.a) P.pos
    (P.good.sparse (unSim P.a P.s z) _ (div_pos hr P.pos))
  rw [patch_scale _ _ _ _ _ _ P.pos] at hh
  exact hh

theorem localBound (z : Space) {r : ℝ} (hr : 0 < r) :
    Area (P.body ∩ Metric.closedBall z r) (10000*r^2) :=
  Area.image_ball P.pos (P.good.localBound _ _ (div_pos hr P.pos))

theorem disk {x : Space} (hx : x ∈ P.body) {r : ℝ} (hr : 0 < r)
    (hr' : r ≤ 10*P.s) : Disk P.body x r := by
  obtain ⟨u,hu,rfl⟩ := hx
  exact Disk.lift _ P.pos (P.good.disk _ hu _ (div_pos hr P.pos) ((div_le_iff₀ P.pos).mpr hr'))

theorem off {u : Space} (hu : u ∈ P.body) {k : ℕ} (hk : k ∉ Set.range P.q) :
    coord u (k+2) = coord P.a (k+2) := by
  obtain ⟨w,hw,rfl⟩ := hu
  rw [coord_sim,P.good.supported _ hw k hk,mul_zero,add_zero]

theorem high {u : Space} (hu : u ∈ P.body)
    (ha : ∀ k ∈ Set.range P.q, coord P.a (k+2) = 0) :
    ∃ k ∈ Set.range P.q, coord u (k+2) = P.s := by
  obtain ⟨w,hw,rfl⟩ := hu
  obtain ⟨k,hk,he⟩ := P.good.high w hw
  exact ⟨k,hk,by rw [coord_sim,he,ha k hk,mul_one,zero_add]⟩

end Piece

section Forest
variable {ι : Type} {B : Set Space} {F : ι → Piece}

/-- Attach the lifted parts. The unshifted base of each piece is already
contained in B when this operation is used for the construction. -/
def attach (B : Set Space) (F : ι → Piece) : Set Space :=
  B ∪ ⋃ i, (F i).body

theorem attach_left (B : Set Space) (F : ι → Piece) : B ⊆ attach B F :=
  Set.subset_union_left

theorem attach_right (B : Set Space) (F : ι → Piece) (i : ι) :
    (F i).body ⊆ attach B F :=
  (Set.subset_iUnion (fun j => (F j).body) i).trans Set.subset_union_right

structure Forest (B : Set Space) (F : ι → Piece) : Prop where
  separate : ∀ i j, i ≠ j → Disjoint (Set.range (F i).q) (Set.range (F j).q)
  origin : ∀ i j, ∀ k ∈ Set.range (F i).q, coord (F j).a (k+2) = 0
  free : ∀ i, ∀ k ∈ Set.range (F i).q, ∀ u ∈ B, coord u (k+2) = 0
  budget : ∀ z : Space, ∀ r : ℝ, 0 < r → ∀ t : Finset ι,
    (∑ i ∈ t, (F i).mass z r) ≤ 4*(2*r)^2
  bottom : ∀ z : Space, ∀ r : ℝ, 0 < r → Area (B ∩ Metric.closedBall z r) (64*r^2)

namespace Forest

theorem isolate (h : Forest B F) {i : ι} {z : Space} {r : ℝ}
    (hsize : 2*r < (F i).s) (hmeet : ((F i).body ∩ Metric.closedBall z r).Nonempty) :
    attach B F ∩ Metric.closedBall z r ⊆ (F i).body ∩ Metric.closedBall z r := by
  obtain ⟨u,hu,hb⟩ := hmeet
  obtain ⟨k,hk,he⟩ := (F i).high hu (h.origin i i)
  rintro v ⟨hv,hv'⟩
  have hn : coord v (k+2) ≠ 0 := by
    intro he'
    have hh := coord_dist u v (k+2)
    rw [he,he',sub_zero,abs_of_pos (F i).pos] at hh
    linarith only [hsize,hh,dist_triangle_right u v z,
      Metric.mem_closedBall.mp hb,Metric.mem_closedBall.mp hv']
  refine ⟨?_,hv'⟩
  rcases hv with hv|hv
  · exact False.elim (hn (h.free i k hk v hv))
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hv
  by_cases h' : i = j
  · rwa [h']
  exact False.elim (hn (((F j).off hj (Set.disjoint_left.mp (h.separate i j h') hk)).trans
    (h.origin i j k hk)))

theorem light (P : Piece) {z : Space} {r : ℝ} (hr : 0 < r)
    (hn : ¬ (2*r < P.s ∧ (P.body ∩ Metric.closedBall z r).Nonempty)) :
    Area (P.body ∩ Metric.closedBall z r) (20*P.mass z (3*r)) := by
  by_cases h' : (P.body ∩ Metric.closedBall z r).Nonempty
  · have hs : P.s ≤ 2*r := le_of_not_gt fun e => hn ⟨e,h'⟩
    refine ((P.small z hr).mono (Set.inter_subset_inter_right _ (ball_box z r))).increase ?_
    exact mul_le_mul_of_nonneg_left (patch_mono _ _ _ le_rfl le_rfl (by linarith))
      (by norm_num)
  rw [Set.not_nonempty_iff_eq_empty.mp h']
  exact Area.empty (mul_nonneg (by norm_num) (patch_nonneg ..))

theorem localBound [Countable ι] (h : Forest B F) (z : Space) {r : ℝ} (hr : 0 < r) :
    Area (attach B F ∩ Metric.closedBall z r) (10000*r^2) := by
  by_cases hb : ∃ i, 2*r < (F i).s ∧ ((F i).body ∩ Metric.closedBall z r).Nonempty
  · obtain ⟨i,hsize,hmeet⟩ := hb
    exact ((F i).localBound z hr).mono (h.isolate hsize hmeet)
  have hl (i : ι) := light (F i) (z:=z) hr (fun h' => hb ⟨i,h'⟩)
  have hh : Area ((⋃ i, (F i).body) ∩ Metric.closedBall z r) (20*(4*(2*(3*r))^2)) := by
    rw [Set.iUnion_inter]
    refine ⟨by positivity,(measure_iUnion_le _).trans ?_⟩
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun t => (Finset.sum_le_sum (s:=t) (fun i _ => (hl i).bound)).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hl i).pos),←Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (h.budget z (3*r) (by positivity) t) (by norm_num))
  rw [attach,Set.union_inter_distrib_right]
  exact ((h.bottom z r hr).union hh).increase (by nlinarith [sq_nonneg r])

end Forest
end Forest

end FlatDisks
