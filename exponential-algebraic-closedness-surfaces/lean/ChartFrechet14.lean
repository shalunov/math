module
public import ChartRegularity14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Geo
variable {p r B : ℕ} {D : Data p}

def tableGradient (D : Data p) (a : Index p) (x : Space p) : Space p →L[ℝ] ℝ :=
  ∑ j, D (bump a j) x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) j

theorem tableGradient_apply (a : Index p) (x d : Space p) :
    tableGradient D a x d = ∑ j, d j * D (bump a j) x := by
  simp [tableGradient,mul_comm]

def TableBound (r B : ℕ) (D : Data p) := ∀ a, (∀ i, a i ≤ r) → ∀ x, cube x → |D a x| ≤ B

theorem near_norm (x y : Space p) : near ‖y-x‖ x y := fun j => norm_le_pi_norm (y-x) j

theorem table_lip (h : Coherent r D) (hb : TableBound r B D) {a : Index p}
    (ha : ∀ i, a i < r) {x y : Space p} (hx : cube x) (hy : cube y) :
    |D a y-D a x| ≤ p*(‖y-x‖*B) := by
  apply one_step h a ha hx hy (near_norm x y) (norm_nonneg _)
  intro i z hz _
  apply hb _ _ _ hz
  intro j
  have H := ha j;unfold bump;split <;> omega

/-- A uniform quadratic remainder for the true first-order Taylor polynomial on
any segment in the open cube, with no continuity assumption on the raw table. -/
theorem table_quadratic (h : Coherent r D) (hb : TableBound r B D) {a : Index p}
    (ha : ∀ i, a i + 1 < r) {x y : Space p} (hx : cube x) (hy : cube y) :
    |D a y - D a x - tableGradient D a x (y-x)| ≤
      ((p:ℝ)^2*B)*‖y-x‖^2 := by
  have ha' (i) : a i < r := by have:=ha i;omega
  let G := fun t : ℝ => ∑ j, (y j-x j)*D (bump a j) (mix x y t)
  let f := fun t : ℝ => D a (mix x y t)
  have hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (G t) t := h a ha' x y hx hy
  obtain ⟨t,ht,H⟩ := exists_hasDerivAt_eq_slope f G zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have e0 : mix x y 0 = x := by funext i;simp [mix]
  have e1 : mix x y 1 = y := by funext i;simp [mix]
  simp only [f,e0,e1,sub_zero,div_one] at H
  have hj (i) (j) : bump a i j < r := by have := ha j;unfold bump;split <;> omega
  have hn : near ‖y-x‖ x (mix x y t) := segment_near (near_norm x y) (Ioo_subset_Icc_self ht)
  have hE (i : Fin p) : |D (bump a i) (mix x y t)-D (bump a i) x| ≤ p*(‖y-x‖*B) := by
    apply one_step h _ (hj i) hx (segment hx hy (Ioo_subset_Icc_self ht)) hn (norm_nonneg _)
    intro j z hz _
    apply hb _ _ _ hz
    intro k;have H := hj i k;change bump a i k + (if k=j then 1 else 0) ≤ r;split <;> omega
  rw [← H,tableGradient_apply]
  simp only [G,Pi.sub_apply,← Finset.sum_sub_distrib,← mul_sub]
  have hsum := sum_abs (fun i => (y i-x i)*(D (bump a i) (mix x y t)-D (bump a i) x))
    (B := ‖y-x‖*(p*(‖y-x‖*B))) (fun i => by
      rw [abs_mul];exact mul_le_mul ((near_norm x y) i) (hE i) (abs_nonneg _) (norm_nonneg _))
  simpa only [Fintype.card_fin] using hsum.trans_eq (by simp;ring)

/-- The table gradient is the genuine ambient Fréchet derivative at every
interior point of the parameter cube. -/
theorem table_frechet (h : Coherent r D) (hb : TableBound r B D) {a : Index p}
    (ha : ∀ i, a i + 1 < r) {x : Space p} (hx : cube x) :
    HasFDerivAt (D a) (tableGradient D a x) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  let C : ℝ := (p:ℝ)^2*B
  have hc : 0 ≤ C := by dsimp [C];positivity
  have small : 0 < ε/(C+1) := by positivity
  filter_upwards [(cube_open p).mem_nhds hx,Metric.ball_mem_nhds x small] with y hy hxy
  have hδ : ‖y-x‖ < ε/(C+1) := by simpa [Metric.mem_ball,dist_eq_norm] using hxy
  have hh := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hδ
  have hε : C*‖y-x‖ ≤ ε := by nlinarith [norm_nonneg (y-x)]
  change |D a y-D a x-tableGradient D a x (y-x)| ≤ ε*‖y-x‖
  calc _ ≤ C*‖y-x‖^2 := table_quadratic h hb ha hx hy
       _ = (C*‖y-x‖)*‖y-x‖ := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hε (norm_nonneg _)
/-- Literal segment tables give ordinary joint C^k differentiability at finite
orders, with a single (cofinal) spare order. -/
theorem table_smooth (h : Coherent r D) (hb : TableBound r B D) (k : ℕ) {a : Index p}
    (ha : ∀ i, a i + k < r) : ContDiffOn ℝ k (D a) {u | cube u} := by
  induction k generalizing a with
  | zero =>
    apply contDiffOn_zero.mpr
    have hl : LipschitzOnWith (p*B) (D a) {u | cube u} := by
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro x hx y hy
      simpa [dist_eq_norm,Real.norm_eq_abs,mul_comm,mul_left_comm,mul_assoc] using
        table_lip h hb (a := a) (fun i => by simpa using ha i) hy hx
    exact hl.continuousOn
  | succ k ih =>
    change ContDiffOn ℝ ((k:WithTop ℕ∞)+1) (D a) _
    rw [contDiffOn_succ_iff_fderiv_of_isOpen (cube_open p)]
    have HF (x : Space p) (hx : cube x) : HasFDerivAt (D a) (tableGradient D a x) x :=
      table_frechet h hb (fun i => by have := ha i;omega) hx
    refine ⟨fun x hx => (HF x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    apply ContDiffOn.congr (f := fun x => tableGradient D a x) _ (fun x hx => (HF x hx).fderiv)
    apply ContDiffOn.sum
    intro j _
    apply ContDiffOn.smul_const
    apply ih
    intro i;have := ha i;unfold bump;split <;> omega

theorem JetBound.contDiffOn {f : Space p → ℝ} (h : JetBound r B f) {k : ℕ} (hk : k < r) :
    ContDiffOn ℝ k f {u | cube u} := by
  obtain ⟨_,D,hd,e,hb⟩ := h
  rw [←e]
  exact table_smooth hd hb k (fun _ => by simpa using hk)
theorem double_slice_contDiffAt (g : Space 2 → Space 2) (j : Fin 2) {r B m : ℕ} (hm : m < r)
    (h : JetBound r B (fun u => g (Uniform.Trace14.twiceArg u) j)) {a t : ℝ}
    (ha : a ∈ Ioo 0 2) (ht : t ∈ Ioo 0 2) :
    ContDiffAt ℝ m (fun y => g ![y,t] j) a := by
  let L := fun y : ℝ => (![y/2,t/2] : Space 2)
  have hL : ContDiff ℝ m L := by
    apply contDiff_pi.mpr
    intro i;fin_cases i
    · change ContDiff ℝ _ (fun y : ℝ => y/2);fun_prop
    · exact contDiff_const
  have hA : cube (L a) := by
    intro i;fin_cases i <;> simp [L] <;> constructor <;> linarith [ha.1,ha.2,ht.1,ht.2]
  have hs := ((JetBound.contDiffOn h hm) _ hA).contDiffAt ((cube_open 2).mem_nhds hA)
  have eq (y : ℝ) : Uniform.Trace14.twiceArg (L y) = ![y,t] := by
    ext i;fin_cases i <;> simp [Uniform.Trace14.twiceArg,L] <;> ring
  simpa only [Function.comp_def,eq] using hs.comp a hL.contDiffAt
end EAC.ResultI.Count.HP.Geo
end
