module

public import FlatDisks.Finite

/-!
# One compact set for all finite-dimensional targets

Enumerate the pairs of dimensions and integer distortion bounds. Fit
the associated obstructions above dyadic footprints beside a base square.
Their scales tend to zero and only the base is needed to absorb limit
points. Finally transfer any finite-dimensional normed target to Euclidean
space and normalize the lower Lipschitz constant.
-/

@[expose] public section

noncomputable section
open scoped RealInnerProductSpace lp ENNReal BigOperators
open MeasureTheory Set Finset
namespace FlatDisks

set_option maxHeartbeats 800000

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

section CompactAssembly

def dya (j : ℕ) : ℝ := (1/2:ℝ)^j

theorem dya_pos (j : ℕ) : 0 < dya j := by unfold dya; positivity

theorem dya_le (j : ℕ) : dya j ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem dya_step (j : ℕ) : dya (j+1) + dya (j+1) = dya j := by
  unfold dya
  rw [pow_succ];ring

theorem dya_sum (z : ℝ) (s : Finset ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∑ j ∈ s, clip (dya (j+1)) (dya (j+1)) z r) ≤ 2*r := by
  let g := fun i => max (z-r) (min (dya i) (z+r))
  obtain ⟨n,hn⟩ := s.exists_nat_subset_range
  refine (sum_le_sum_of_subset_of_nonneg hn (fun _ _ _ => clip_nonneg ..)).trans ?_
  have hc (j : ℕ) : clip (dya (j+1)) (dya (j+1)) z r = g j - g (j+1) := by
    rw [clip_diff _ _ (dya_pos _).le hr,dya_step]
  simp_rw [hc]
  rw [sum_range_sub' g]
  have hu : g 0 ≤ z+r := max_le (by linarith) (min_le_right _ _)
  have hl : z-r ≤ g n := le_max_left _ _
  linarith

def trials (j : ℕ) : ℝ := j.unpair.2 + (1:ℝ)
abbrev Target (j : ℕ) := EuclideanSpace ℝ (Fin j.unpair.1)
def axes (j : ℕ) : Supply := branch (Function.Embedding.refl ℕ) j

structure Placed (j : ℕ) (P : Piece) : Prop where
  coords : P.q = axes j
  orig : P.a = pt (dya (j+1)) 0
  width : P.s * P.W = dya (j+1)
  wh : 1 ≤ P.H ∧ P.H ≤ P.W
  test : ∀ f : Space → Target j, ¬BL (plate P.W P.H ∪ P.A) (trials j) f

theorem placed_exists (j : ℕ) : ∃ P : Piece, Placed j P := by
  have ht : 1 ≤ trials j := by unfold trials; simp
  obtain ⟨W,H,V,A,hh,hw,good,prop⟩ := finite_obstruction (Target j) ht (axes j)
  have hp : 0 < W := by linarith
  exact ⟨⟨pt (dya (j+1)) 0,dya (j+1)/W,W,H,V,axes j,A,
    div_pos (dya_pos _) hp,good⟩,rfl,rfl,div_mul_cancel₀ _ hp.ne',⟨hh,hw⟩,prop⟩

namespace Placed
variable {j : ℕ} {P : Piece}

theorem side (h : Placed j P) : P.s ≤ dya (j+1) :=
  (le_mul_of_one_le_right P.pos.le (h.wh.1.trans h.wh.2)).trans h.width.le

theorem height (h : Placed j P) : P.s*P.H ≤ dya (j+1) :=
  (mul_le_mul_of_nonneg_left h.wh.2 P.pos.le).trans h.width.le

theorem base_pos (h : Placed j P) {u : Space} (hu : u ∈ P.base) :
    ∃ x ∈ Icc (0:ℝ) (dya j), ∃ y ∈ Icc (0:ℝ) (dya (j+1)), pt x y = u := by
  obtain ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩ := hu
  rw [h.orig,sim,←pt_mul,←pt_add,zero_add]
  exact ⟨_,⟨add_nonneg (dya_pos _).le (mul_nonneg P.pos.le ha.1),
    by linarith [mul_le_mul_of_nonneg_left ha.2 P.pos.le,h.width,dya_step j]⟩,
    _,⟨mul_nonneg P.pos.le hb.1,(mul_le_mul_of_nonneg_left hb.2 P.pos.le).trans h.height⟩,rfl⟩

theorem in_base (h : Placed j P) : P.base ⊆ plate 1 1 := by
  intro u hu
  obtain ⟨x,hx,y,hy,rfl⟩ := h.base_pos hu
  exact pt_plate ⟨hx.1,hx.2.trans (dya_le _)⟩ ⟨hy.1,hy.2.trans (dya_le _)⟩

theorem near_zero (h : Placed j P) {u : Space} (hu : u ∈ P.body) :
    dist u 0 ≤ 3*dya j := by
  obtain ⟨v,hv,hd⟩ := P.near hu
  obtain ⟨x,hx,y,hy,rfl⟩ := h.base_pos hv
  have hh := norm_pt_le x y
  rw [abs_of_nonneg hx.1,abs_of_nonneg hy.1] at hh
  refine (dist_triangle _ (pt x y) _).trans ?_
  rw [dist_zero_right]
  linarith [hx.2,hy.2,h.side,dya_step j,dya_pos j]

end Placed

namespace Placed
variable {F : ℕ → Piece}

theorem forest (h : ∀ j, Placed j (F j)) : Forest (plate 1 1) F := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j hij
    rw [(h i).coords,(h j).coords]
    exact branch_sep _ hij
  · intro i j k _
    rw [(h j).orig,pt_tail]
  · rintro i k _ _ ⟨x,hx,y,hy,rfl⟩
    exact pt_tail ..
  · intro z r hr s
    have hh (i : ℕ) :
        (F i).mass z r ≤ clip (dya (i+1)) (dya (i+1)) (coord z 0) r * (2*r) := by
      rw [Piece.mass,patch,(h i).orig,pt_x,(h i).width]
      exact mul_le_mul_of_nonneg_left (clip_window _ _ _ hr.le) (clip_nonneg ..)
    refine (sum_le_sum fun i _ => hh i).trans ?_
    rw [←Finset.sum_mul]
    have hu := mul_le_mul_of_nonneg_right (dya_sum (coord z 0) s hr.le)
      (show 0 ≤ 2*r by positivity)
    nlinarith only [hu,sq_nonneg r]
  intro z r hr
  have hh := sheet_ball 0 z 1 1 hr.le
  rw [zero_sheet] at hh
  exact hh.increase (by nlinarith [sq_nonneg r])

theorem compact (h : ∀ j, Placed j (F j)) : IsCompact (attach (plate 1 1) F) := by
  classical
  rw [isCompact_iff_finite_subcover]
  intro ι U ho hc
  have h0 : (0:Space) ∈ plate 1 1 := by
    have hz : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    simpa only [pt_zero] using pt_plate hz hz
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hc (attach_left _ F h0))
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp (ho i) 0 hi
  have ht : Filter.Tendsto (fun j => 3*dya j) Filter.atTop (nhds 0) := by
    simpa only [mul_zero,dya] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul 3
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp ht ε hε)
  have hsmall : IsCompact (plate 1 1 ∪ ⋃ j ∈ Finset.range N, (F j).body) :=
    (compact_plate 1 1).union ((Finset.range N).isCompact_biUnion fun j _ => (F j).compact)
  have sub : plate 1 1 ∪ ⋃ j ∈ Finset.range N, (F j).body ⊆ attach (plate 1 1) F :=
    Set.union_subset (attach_left ..) (Set.iUnion₂_subset fun j _ => attach_right _ _ j)
  obtain ⟨s,hs⟩ := hsmall.elim_finite_subcover U ho (sub.trans hc)
  refine ⟨insert i s,fun x hx => ?_⟩
  by_cases he : x ∈ plate 1 1 ∪ ⋃ j ∈ Finset.range N, (F j).body
  · obtain ⟨a,ha,hx'⟩ := Set.mem_iUnion₂.mp (hs he)
    exact Set.mem_iUnion₂.mpr ⟨a,Finset.mem_insert_of_mem ha,hx'⟩
  have hx' := (show x ∈ plate 1 1 ∨ x ∈ ⋃ j, (F j).body from hx).resolve_left
    (fun ha => he (Or.inl ha))
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx'
  have g : N ≤ j := le_of_not_gt fun e =>
    he (Or.inr (Set.mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr e,hj⟩))
  have hsmall' := hN j g
  rw [Real.dist_eq,sub_zero,abs_of_pos (by have := dya_pos j; positivity)] at hsmall'
  exact Set.mem_iUnion₂.mpr ⟨i,Finset.mem_insert_self _ _,
    hb (Metric.mem_ball.mpr (((h j).near_zero hj).trans_lt hsmall'))⟩

theorem diam (h : ∀ j, Placed j (F j)) : Metric.diam (attach (plate 1 1) F) ≤ 6 := by
  have near (x : Space) (hx : x ∈ attach (plate 1 1) F) : dist x 0 ≤ 3 := by
    rcases hx with ⟨a,ha,b,hb,rfl⟩|hx
    · have hh := norm_pt_le a b
      rw [dist_zero_right]
      rw [abs_of_nonneg ha.1,abs_of_nonneg hb.1] at hh
      linarith [ha.2,hb.2]
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    linarith [(h j).near_zero hj,dya_le j]
  exact Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy =>
    (dist_triangle_right _ _ 0).trans (by linarith [near x hx,near y hy])

theorem disk (h : ∀ j, Placed j (F j)) {u : Space} (hu : u ∈ attach (plate 1 1) F)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ Metric.diam (attach (plate 1 1) F)) :
    Disk (attach (plate 1 1) F) u r := by
  have hs : r/10 ≤ 1 := by linarith [diam h]
  have from_base {v : Space} (hv : v ∈ plate 1 1) (hd : dist v u ≤ r/2) :
      Disk (attach (plate 1 1) F) u r := by
    have hv' : v ∈ sheet 0 1 1 := by rwa [zero_sheet]
    exact sheet_disk hv' (by rw [zero_sheet]; exact attach_left ..) hd hr hs hs
  rcases hu with hu|hu
  · exact from_base hu (by rw [dist_self]; positivity)
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hu
  rcases le_or_gt r (10*(F j).s) with h'|h'
  · exact ((F j).disk hj hr h').mono (attach_right _ _ j)
  obtain ⟨v,hv,hd⟩ := (F j).near hj
  exact from_base ((h j).in_base hv) (by rw [dist_comm];linarith)

theorem trial (h : ∀ j, Placed j (F j)) (j : ℕ) (f : Space → Target j) :
    ¬BL (attach (plate 1 1) F) (trials j) f := by
  intro hf
  exact (h j).test _ (hf.child (F j) ((h j).in_base.trans (attach_left ..)) (attach_right _ _ _))

theorem noBL (h : ∀ j, Placed j (F j)) (k : ℕ) (D : ℝ)
    (f : Space → EuclideanSpace ℝ (Fin k)) : ¬BL (attach (plate 1 1) F) D f := by
  intro hf
  obtain ⟨d,hd⟩ := exists_nat_gt D
  have he := trial h (Nat.pair k d)
  unfold Target trials at he
  rw [Nat.unpair_pair] at he
  apply he f
  exact ⟨hf.lo,fun _ hu _ hv => (hf.hi hu hv).trans
    (mul_le_mul_of_nonneg_right (show D ≤ (d:ℝ)+1 by linarith) (norm_nonneg _))⟩

end Placed
end CompactAssembly

section Targets
variable {X : Set Space}

/-- Passing from a bi-Lipschitz map on the subtype to global notation with
an arbitrary extension off X and with lower Lipschitz bound one. -/
theorem normalize {k : ℕ} {g : X → EuclideanSpace ℝ (Fin k)} {K L : NNReal}
    (hu : LipschitzWith K g) (hl : AntilipschitzWith L g) :
    ∃ f : Space → EuclideanSpace ℝ (Fin k), BL X ((L:ℝ)*(K:ℝ)) f := by
  classical
  let f := fun x : Space => if h : x ∈ X then (L:ℝ) • g ⟨x,h⟩ else 0
  have eq (x : Space) (hx : x ∈ X) (y : Space) (hy : y ∈ X) :
      ‖f x - f y‖ = (L:ℝ) * dist (g ⟨x,hx⟩) (g ⟨y,hy⟩) := by
    rw [←dist_eq_norm]
    simp only [f,dite_eq_left hx,dite_eq_left hy,dist_smul₀,Real.norm_of_nonneg L.coe_nonneg]
  refine ⟨f,?_,?_⟩
  · intro x hx y hy
    rw [eq _ hx _ hy,← dist_eq_norm]
    exact hl.le_mul_dist ⟨x,hx⟩ ⟨y,hy⟩
  intro x hx y hy
  rw [eq _ hx _ hy,←dist_eq_norm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu.dist_le_mul ⟨x,hx⟩ ⟨y,hy⟩) L.coe_nonneg

theorem rule_out
    (h : ∀ k D, ∀ f : Space → EuclideanSpace ℝ (Fin k), ¬BL X D f)
    (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (f : X → Z) (K L : NNReal) (hu : LipschitzWith K f) (hl : AntilipschitzWith L f) :
    False := by
  let k := Module.finrank ℝ Z
  let e : Z ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace,Fintype.card_fin])
  have hp := e.toContinuousLinearMap.lipschitzWith.comp hu
  have hm := e.antilipschitzWith.comp hl
  obtain ⟨g,hg⟩ := normalize hp hm
  exact h k _ g hg

end Targets

end FlatDisks
