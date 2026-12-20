module
public import SKPressurePassage

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t : ℝ} {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure CompactX}
variable {c : ℝ → ℝ} {D : Set ℝ}
variable {n : ℕ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}
variable {N : ℕ → ℕ}
variable {z : GridSpace β} {f : ℝ × ℝ → ℝ} {K : Kern}

variable {F : Kern → ℝ}

theorem corrected_convex (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F) :
    ConvexOn ℝ Set.univ F := by
  refine ⟨convex_univ,?_⟩
  intro X a Y b s t hs ht e
  exact le_of_tendsto_of_tendsto' (h _) (((h X).const_smul s).add ((h Y).const_smul t))
    (fun n => (quenched_convex hg hb n 1 (-(1^2*β^2/4))).2 a b hs ht e)

theorem chord_back (cF : ConvexOn ℝ Set.univ F) (X Y : Kern) {r : ℝ} (hr : 0 < r) :
    r*(F X-F Y) ≤ F (X + r • (X-Y)) - F X := by
  have p : 0 < 1+r := by positivity
  have a := cF.2 (Set.mem_univ (X + r • (X-Y))) (Set.mem_univ Y)
    (show 0 ≤ 1/(1+r) by positivity) (show 0 ≤ r/(1+r) by positivity)
    (by rw [← add_div,div_self p.ne'])
  have eq : (1/(1+r)) • (X+r • (X-Y)) + (r/(1+r)) • Y = X := by
    have y : X+r • X = (1+r) • X := by rw [add_smul,one_smul]
    rw [show r/(1+r) = 1/(1+r)*r by ring,mul_smul,← smul_add,
      add_assoc,smul_sub,sub_add_cancel,y,smul_smul,div_mul_cancel₀ _ p.ne',one_smul]
  rw [eq,smul_eq_mul,smul_eq_mul] at a
  field_simp at a
  linarith

theorem contact_plane (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    {D : Kern} (e : contactValue β F K D = envelope β F K) (Y : Kern) :
    F (shiftedMark (β^2/4) K D) - F Y ≤
      inner ℝ D (shiftedMark (β^2/4) K D - Y) := by
  let a := β^2/4
  let X := shiftedMark a K D
  let V := X-Y
  have ha : 0 < a := by unfold a;positivity
  have q (u : ℝ) (hu : 0 < u) : F X - F Y ≤ inner ℝ D V + (u/2)*‖V‖^2 := by
    have b := le_ciSup (contact_bdd hg hb h K) (D+u • V)
    change contactValue β F K _ ≤ envelope β F K at b
    rw [← e] at b
    change F (shiftedMark a K (D+u • V)) - a*‖D+u • V‖^2 ≤ F X - a*‖D‖^2 at b
    have g : shiftedMark a K (D+u • V) = X+(2*a*u) • V := by
      unfold X shiftedMark;rw [smul_add,mul_smul (2*a),add_assoc]
    rw [g,norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos hu,real_inner_smul_right] at b
    have j := chord_back (corrected_convex hg hb h) X Y (by positivity : 0 < 2*a*u)
    change 2*a*u*(F X-F Y) ≤ F (X+(2*a*u) • V) - F X at j
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*a*u)
    linarith
  have c : Continuous (fun u : ℝ => inner ℝ D V + (u/2)*‖V‖^2) := by fun_prop
  have l := c.continuousWithinAt (x := 0) (s := Set.Ioi (0:ℝ)) |>.tendsto
  simp only [zero_div,zero_mul,add_zero] at l
  exact ge_of_tendsto l (Eventually.mono self_mem_nhdsWithin q)


theorem fenchel_equality (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    {D : Kern} (e : contactValue β F K D = envelope β F K) :
    IsGreatest (Set.range fun Y => inner ℝ D Y - F Y)
      (inner ℝ D (shiftedMark (β^2/4) K D) - F (shiftedMark (β^2/4) K D)) := by
  refine ⟨⟨_,rfl⟩,?_⟩
  rintro _ ⟨Y,rfl⟩
  have a := contact_plane hg hb h e Y
  rw [inner_sub_right] at a
  linarith

theorem contact_derivative (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    {D : Kern} (e : contactValue β F K D = envelope β F K) :
    HasFDerivAt F (InnerProductSpace.toDual ℝ Kern D) (shiftedMark (β^2/4) K D) := by
  let a := β^2/4
  let b := (2*a)⁻¹
  have ha : 0 < a := by unfold a;positivity
  have hp : 0 < b := by unfold b;positivity
  let X := shiftedMark a K D
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro δ hd
  have l : Tendsto (fun V : Kern => a*b^2*‖V‖) (𝓝 0) (𝓝 0) := by
    have t : Continuous (fun V : Kern => a*b^2*‖V‖) := by fun_prop
    have m := t.tendsto 0
    simp only [norm_zero,mul_zero] at m
    exact m
  filter_upwards [l.eventually (gt_mem_nhds hd)] with V hV
  have u := contact_plane hg hb h e (X+V)
  change F X - F (X+V) ≤ inner ℝ D (X-(X+V)) at u
  rw [inner_sub_right,inner_add_right] at u
  rw [InnerProductSpace.toDual_apply_apply,Real.norm_of_nonneg]
  · have z := le_ciSup (contact_bdd hg hb h K) (D+b • V)
    change contactValue β F K _ ≤ envelope β F K at z
    rw [← e] at z
    change F (shiftedMark a K (D+b • V)) - a*‖D+b • V‖^2 ≤ F X-a*‖D‖^2 at z
    have p : 2*a*b = 1 := mul_inv_cancel₀ (by positivity)
    have q : shiftedMark a K (D+b • V) = X+V := by
      unfold X shiftedMark;rw [smul_add,← mul_smul,p,one_smul,add_assoc]
    rw [q,norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos hp,real_inner_smul_right] at z
    change F (X+V)-F X-inner ℝ D V ≤ δ*‖V‖
    have v : a*b^2*‖V‖ ≤ δ := hV.le
    linarith only [z,congrArg (fun x => x*inner ℝ D V) p,
      mul_le_mul_of_nonneg_right v (norm_nonneg V)]
  · change 0 ≤ F (X+V)-F X-inner ℝ D V
    linarith

theorem contact_compare (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    {D : Kern} (e : contactValue β F K D = envelope β F K) (J : Kern) :
    envelope β F K - envelope β F J ≤ inner ℝ D (K-J) := by
  have a := contact_plane hg hb h e (shiftedMark (β^2/4) J D)
  have b : contactValue β F J D ≤ envelope β F J := le_ciSup (contact_bdd hg hb h J) D
  rw [← e]
  unfold contactValue shiftedMark at b ⊢
  unfold shiftedMark at a
  rw [add_sub_add_right_eq_sub] at a
  linarith

-- REPORTS
end SK
end
end
#check SK.corrected_convex
#print axioms SK.corrected_convex
#check SK.chord_back
#print axioms SK.chord_back
#check SK.contact_plane
#print axioms SK.contact_plane
#check SK.fenchel_equality
#print axioms SK.fenchel_equality
#check SK.contact_derivative
#print axioms SK.contact_derivative
#check SK.contact_compare
#print axioms SK.contact_compare
