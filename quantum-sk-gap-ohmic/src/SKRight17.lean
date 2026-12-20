module
public import SKLFull
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.ENNReal.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Function.Floor

/- Source module SKRayNative -/
/- Upstream SKR102FreePinIsing.lean -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}

/-- Exact free arc at an arbitrary fixed duration: the original
quantum propagator is the true telegraph kernel, with its scalar factor. -/
theorem r102_exact_free_arc (Γ a b : ℝ) (x y : Cube n) :
    propM (0 : Cube n → ℝ) Γ a b x y =
      (Real.exp ((n:ℝ)*(Γ*(b-a))) * trans Γ (b-a) x y : ℝ) := by
  have z : energy (0 : Sample n) = 0 := by funext u; simp [energy]
  have r := trotter (0 : Sample n) Γ (b-a)
  rw [H,z,← propM_energy] at r
  apply tendsto_nhds_unique ((continuous_apply_apply x y).continuousAt.tendsto.comp r)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  have e := path_sum (0 : Sample n) Γ (b-a) ((k:ℝ)⁻¹) k x y
  change slices (0 : Sample n) Γ (b-a) k x y = ((kernel (0 : Sample n) Γ (b-a) k x y : ℝ) : ℂ) at e
  change (↑(Real.exp ((n:ℝ)*(Γ*(b-a))) * trans Γ (b-a) x y) : ℂ) =
    slices (0 : Sample n) Γ (b-a) k x y
  rw [e,kernel_scale (0 : Sample n) Γ (b-a) hk]
  have hz : tilt (0 : Sample n) Γ ((b-a)*(k:ℝ)⁻¹) = trans Γ ((b-a)*(k:ℝ)⁻¹) := by
    funext u v
    simp [tilt,z]
  rw [pathArc,hz,free_compose,show (k:ℝ)*((b-a)*(k:ℝ)⁻¹)=b-a by field_simp]

theorem r102_exact_site_arc (Γ a b : ℝ) (x y : Cube 1) :
    propM (0 : Cube 1 → ℝ) Γ a b x y = (pair Γ (b-a) (x 0) (y 0) : ℂ) := by
  rw [r102_exact_free_arc,one_spin]
  simp [trans]

def r102OrdPinPlan (l : List (ℝ × Cube n)) : Plan n :=
  l.map (fun u => (u.1,fun z => if z=u.2 then 1 else 0))

noncomputable def r102OrdPinChain (Γ v : ℝ) (y : Cube n) :
    ℝ → Cube n → List (ℝ × Cube n) → ℂ
  | a,x,[] => propM 0 Γ a v x y
  | a,x,u::l => propM 0 Γ a u.1 x u.2 * r102OrdPinChain Γ v y u.1 u.2 l

theorem r102_ord_pin_chain_mul (Γ β v : ℝ) (y : Cube n) (l : List (ℝ × Cube n))
    (a : ℝ) (x : Cube n) :
    (markedM (0 : Cube n → ℝ) Γ β a (r102OrdPinPlan l) * propM 0 Γ β v : Mat (Cube n)) x y =
      r102OrdPinChain Γ v y a x l := by
  induction l generalizing a x with
  | nil =>
    simp only [r102OrdPinPlan,List.map_nil,markedM,propM_join,r102OrdPinChain]
  | cons u l ih =>
    simp only [r102OrdPinPlan,List.map_cons,markedM,r102OrdPinChain]
    rw [Matrix.mul_assoc,Matrix.mul_assoc]
    have e (i : Cube n) :
        (Matrix.diagonal (fun z => if z=u.2 then (1:ℂ) else 0) *
          (markedM (0 : Cube n → ℝ) Γ β u.1 (r102OrdPinPlan l) * propM 0 Γ β v) : Mat (Cube n)) i y =
        if i=u.2 then r102OrdPinChain Γ v y u.1 u.2 l else 0 := by
      rw [Matrix.diagonal_mul]
      by_cases h : i=u.2
      · subst i
        simp [ih]
      · simp [h]
    change (propM (0 : Cube n→ℝ) Γ a u.1 *
      (Matrix.diagonal _ * (markedM 0 Γ β u.1 (r102OrdPinPlan l) * propM 0 Γ β v)) : Mat (Cube n)) x y = _
    rw [Matrix.mul_apply]
    simp only [e,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem r102_ord_pins_cycle (Γ β : ℝ) (u : ℝ × Cube n) (l : List (ℝ × Cube n)) :
    Matrix.trace (markedM (0 : Cube n → ℝ) Γ β 0 (r102OrdPinPlan (u::l))) =
      r102OrdPinChain Γ (β+u.1) u.2 u.1 u.2 l := by
  have shift : propM (0 : Cube n → ℝ) Γ 0 u.1 = propM 0 Γ β (β+u.1) := by
    unfold propM
    rw [show 0-u.1=β-(β+u.1) by ring]
  simp only [r102OrdPinPlan,List.map_cons,markedM]
  rw [Matrix.trace_mul_comm,Matrix.mul_assoc,shift]
  change Matrix.trace (Matrix.diagonal (fun z => if z=u.2 then (1:ℂ) else 0) *
    (markedM (0 : Cube n → ℝ) Γ β u.1 (r102OrdPinPlan l) * propM 0 Γ β (β+u.1))) = _
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul,r102_ord_pin_chain_mul,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- The genuine pin-event mass itself is the cyclic edge product. The
clock list is the actual ordered set used by the inherited pins_trace. -/
theorem r102_exact_pin_event_cycle {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 < β)
    (x : Rail n) (S : Finset ℝ) {u : ℝ} {l : List ℝ}
    (h : S.sort (· ≤ ·) = u::l) :
    ((freeLoops n Γ β).real (pinEvent β x S) : ℂ) =
      r102OrdPinChain Γ (β+atUnit β u) (x u) (atUnit β u) (x u)
        (l.map (fun t => (atUnit β t,x t))) / ↑((2 * Real.cosh (β*Γ))^n) := by
  rw [pins_trace hg hb,h]
  have e : pins β x (u::l) =
      r102OrdPinPlan ((atUnit β u,x u)::l.map (fun t => (atUnit β t,x t))) := by
    simp [pins,r102OrdPinPlan,List.map_map,Function.comp_def]
  rw [e,r102_ord_pins_cycle]

def r102PinJ (Γ h : ℝ) : ℝ :=
  Real.log (pair Γ h false false / pair Γ h false true) / 2

def r102PinPref (Γ h : ℝ) : ℝ :=
  pair Γ h false true * Real.exp (r102PinJ Γ h)

theorem r102_pair_off_pos {Γ h : ℝ} (hg : 0 < Γ) (hh : 0 < h) :
    0 < pair Γ h false true := by
  simp only [pair,Bool.false_eq_true,if_false,neg_mul,one_mul]
  have e := Real.exp_lt_exp.mpr (show h*(-Γ)<h*Γ by nlinarith)
  linarith

theorem r102_pair_off_lt_diag (Γ h : ℝ) : pair Γ h false true < pair Γ h false false := by
  simp only [pair,Bool.false_eq_true,if_false,if_true,one_mul,neg_mul]
  linarith [Real.exp_pos (h*(-Γ))]

theorem r102_pin_J_pos {Γ h : ℝ} (hg : 0 < Γ) (hh : 0 < h) : 0 < r102PinJ Γ h :=
  div_pos (Real.log_pos ((lt_div_iff₀ (r102_pair_off_pos hg hh)).mpr
    (by simpa only [one_mul] using r102_pair_off_lt_diag Γ h))) (by norm_num)

theorem r102_pin_pref_pos {Γ h : ℝ} (hg : 0 < Γ) (hh : 0 < h) : 0 < r102PinPref Γ h :=
  mul_pos (r102_pair_off_pos hg hh) (Real.exp_pos _)

/-- Every strictly positive clock step is exactly a nonnegative
nearest-neighbor Ising bond; its common prefactor cancels in the
normalized finite pin law. -/
theorem r102_free_Ising_bond {Γ h : ℝ} (hg : 0 < Γ) (hh : 0 < h) (x y : Bool) :
    pair Γ h x y = r102PinPref Γ h *
      Real.exp (r102PinJ Γ h * (s (fun _ : Fin 1 => x) 0 * s (fun _ : Fin 1 => y) 0)) := by
  have d := r102_pair_off_pos hg hh
  have e : Real.exp (r102PinJ Γ h+r102PinJ Γ h) =
      pair Γ h false false / pair Γ h false true := by
    unfold r102PinJ
    rw [show Real.log (pair Γ h false false / pair Γ h false true)/2 +
      Real.log (pair Γ h false false / pair Γ h false true)/2 =
      Real.log (pair Γ h false false / pair Γ h false true) by ring,Real.exp_log]
    exact div_pos (d.trans (r102_pair_off_lt_diag Γ h)) d
  have dd : r102PinPref Γ h * Real.exp (r102PinJ Γ h) = pair Γ h false false := by
    rw [r102PinPref,mul_assoc,← Real.exp_add,e]
    field_simp
  have oo : r102PinPref Γ h * Real.exp (-r102PinJ Γ h) = pair Γ h false true := by
    rw [r102PinPref,mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  cases x <;> cases y
  · simpa [s] using dd.symm
  · simpa [s] using oo.symm
  · simpa [s,show pair Γ h true false=pair Γ h false true by simp [pair]] using oo.symm
  · simpa [s,show pair Γ h true true=pair Γ h false false by simp [pair]] using dd.symm

end SK
end
end

/- Upstream SKR102GridPushforward.lean -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β : ℝ}

abbrev R102GridStates (k : ℕ) := Fin (k+1) → Bool

def r102GridSample (β : ℝ) (k : ℕ) (p : History 1) : R102GridStates k :=
  fun i => rail β p (r102GridPin k i) 0

def r102GridPinSet (k : ℕ) : Finset ℝ := Finset.univ.image (r102GridPin k)

def r102GridRail (k : ℕ) (σ : R102GridStates k) (u : ℝ) : Cube 1 :=
  fun _ => if h : ∃ i, r102GridPin k i = u then σ h.choose else false

theorem r102_grid_sample_meas (β : ℝ) (k : ℕ) :
    Measurable (r102GridSample β k) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_pi_apply (0:Fin 1)).comp
    ((measurable_pi_apply (r102GridPin k i)).comp (rail_m β))

theorem r102_grid_rail_pin (k : ℕ) (σ : R102GridStates k) (i : Fin (k+1)) (j : Fin 1) :
    r102GridRail k σ (r102GridPin k i) j = σ i := by
  unfold r102GridRail
  have e : ∃ v, r102GridPin k v = r102GridPin k i := ⟨i,rfl⟩
  rw [dif_pos e,r102_grid_pin_injective k e.choose_spec]

theorem r102_grid_sample_atom (β : ℝ) (k : ℕ) (σ : R102GridStates k) :
    r102GridSample β k ⁻¹' {σ} = pinEvent β (r102GridRail k σ) (r102GridPinSet k) := by
  ext p
  change r102GridSample β k p = σ ↔ ∀ t ∈ r102GridPinSet k, rail β p t = r102GridRail k σ t
  constructor
  · intro h t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    funext j
    have e : j = 0 := Fin.eq_zero j
    rw [e,r102_grid_rail_pin]
    exact congrFun h i
  · intro h
    funext i
    have e := h (r102GridPin k i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    change rail β p (r102GridPin k i) 0 = σ i
    rw [e,r102_grid_rail_pin]

def r102GridLaw (Γ β : ℝ) (k : ℕ) : Measure (R102GridStates k) :=
  (freeLoops 1 Γ β).map (r102GridSample β k)

theorem r102_grid_law_prob (hg : 0 ≤ Γ) (hb : 0 < β) (k : ℕ) :
    IsProbabilityMeasure (r102GridLaw Γ β k) := by
  have := free_prob hg hb 1
  exact ((Measure.isProbabilityMeasure_map_iff (r102_grid_sample_meas β k).aemeasurable).2 inferInstance)

theorem r102_grid_atom_mass (Γ β : ℝ) (k : ℕ) (σ : R102GridStates k) :
    (r102GridLaw Γ β k).real {σ} =
      (freeLoops 1 Γ β).real (pinEvent β (r102GridRail k σ) (r102GridPinSet k)) := by
  simp only [r102GridLaw,measureReal_def,Measure.map_apply (r102_grid_sample_meas β k)
    (measurableSet_singleton σ),r102_grid_sample_atom]

theorem r102_grid_atom_cycle (hg : 0 ≤ Γ) (hb : 0 < β) (k : ℕ) (σ : R102GridStates k)
    {u : ℝ} {l : List ℝ} (h : (r102GridPinSet k).sort (· ≤ ·) = u::l) :
    ((r102GridLaw Γ β k).real {σ} : ℂ) =
      r102OrdPinChain Γ (β+atUnit β u) (r102GridRail k σ u)
        (atUnit β u) (r102GridRail k σ u)
        (l.map (fun t => (atUnit β t,r102GridRail k σ t))) / ↑(2 * Real.cosh (β*Γ)) := by
  rw [r102_grid_atom_mass]
  simpa only [pow_one] using r102_exact_pin_event_cycle hg hb (r102GridRail k σ) (r102GridPinSet k) h

theorem r102_grid_integral_sum (hg : 0 ≤ Γ) (hb : 0 < β) (k : ℕ) (f : R102GridStates k → ℝ) :
    (∫ p, f (r102GridSample β k p) ∂freeLoops 1 Γ β) =
      ∑ σ, (r102GridLaw Γ β k).real {σ} * f σ := by
  have := r102_grid_law_prob hg hb k
  have m : Measurable f := measurable_of_finite _
  have bi : Integrable f (r102GridLaw Γ β k) :=
    Integrable.of_bound m.aestronglyMeasurable (∑ σ, ‖f σ‖)
      (Eventually.of_forall fun i => Finset.single_le_sum (fun j _ => norm_nonneg (f j))
        (Finset.mem_univ i))
  calc
    _ = ∫ σ, f σ ∂r102GridLaw Γ β k :=
      (integral_map (r102_grid_sample_meas β k).aemeasurable m.aestronglyMeasurable).symm
    _ = _ := by simpa only [smul_eq_mul] using integral_fintype bi

def r102GridSign (k : ℕ) (σ : R102GridStates k) (i : Fin (k+1)) : ℝ :=
  if σ i then -1 else 1

def r102GridAction (β h : ℝ) (K : Kern) (k : ℕ) (σ : R102GridStates k) : ℝ :=
  (∑ i : Fin (k+1) × Fin (k+1), r102GridK K k i *
    (r102GridSign k σ i.1 * r102GridSign k σ i.2)) +
    h*β * ∑ i, r102GridWeight k i * r102GridSign k σ i

theorem r102_grid_action_sample (β h : ℝ) (K : Kern) (k : ℕ) (p : History 1) :
    r102MeshTilt β h K k p = r102GridAction β h K k (r102GridSample β k p) := by
  rw [r102MeshTilt,r102_mesh_mark_grid,r102_mesh_bias_grid]
  rfl

def r102GridExpoE (Γ β h : ℝ) (K : Kern) (k : ℕ) (f : R102GridStates k → ℝ) : ℝ :=
  (∑ σ, (r102GridLaw Γ β k).real {σ} * (Real.exp (r102GridAction β h K k σ) * f σ)) /
    (∑ σ, (r102GridLaw Γ β k).real {σ} * Real.exp (r102GridAction β h K k σ))

theorem r102_grid_normalized_projection (hg : 0 ≤ Γ) (hb : 0 < β) (h : ℝ) (K : Kern)
    (k : ℕ) (f : R102GridStates k → ℝ) :
    expoE (freeLoops 1 Γ β) (r102MeshTilt β h K k) (fun p => f (r102GridSample β k p)) =
      r102GridExpoE Γ β h K k f := by
  simp only [expoE,expoZ,r102_grid_action_sample,r102GridExpoE]
  rw [r102_grid_integral_sum hg hb k
    (fun σ => Real.exp (r102GridAction β h K k σ) * f σ),
    r102_grid_integral_sum hg hb k (fun σ => Real.exp (r102GridAction β h K k σ))]

/-- Once the exact free backbone is expressed as an Ising action up
to its constant factor, that constant disappears algebraically in the
normalized physical finite graph expectation. -/
theorem r102_grid_remove_common_pref (Γ β h : ℝ) (K : Kern) (k : ℕ)
    (backbone : R102GridStates k → ℝ) {c : ℝ} (hc : c ≠ 0)
    (base : ∀ σ, (r102GridLaw Γ β k).real {σ} = c*Real.exp (backbone σ))
    (f : R102GridStates k → ℝ) :
    r102GridExpoE Γ β h K k f =
      (∑ σ, Real.exp (backbone σ+r102GridAction β h K k σ) * f σ) /
       (∑ σ, Real.exp (backbone σ+r102GridAction β h K k σ)) := by
  unfold r102GridExpoE
  simp only [base,Real.exp_add]
  have a : (∑ σ, c * Real.exp (backbone σ) * (Real.exp (r102GridAction β h K k σ) * f σ)) =
      c * ∑ σ, Real.exp (backbone σ) * Real.exp (r102GridAction β h K k σ) * f σ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have b : (∑ σ, c * Real.exp (backbone σ) * Real.exp (r102GridAction β h K k σ)) =
      c * ∑ σ, Real.exp (backbone σ) * Real.exp (r102GridAction β h K k σ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [a,b,mul_div_mul_left _ _ hc]

end SK
end
end

/- Upstream SKR102GridBackbone.lean -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

def r102GridIndex (k : ℕ) (t : ℝ) : Fin (k+1) :=
  if h : ∃ i, r102GridPin k i = t then h.choose else 0

theorem r102_grid_index_eq (k : ℕ) {t : ℝ} (ht : t ∈ r102GridPinSet k) :
    r102GridPin k (r102GridIndex k t) = t := by
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ht
  have ex : ∃ i, r102GridPin k i = t := ⟨i,hi⟩
  rw [r102GridIndex,dif_pos ex]
  exact ex.choose_spec

theorem r102_grid_rail_index (k : ℕ) (σ : R102GridStates k) {t : ℝ}
    (ht : t ∈ r102GridPinSet k) (j : Fin 1) :
    r102GridRail k σ t j = σ (r102GridIndex k t) := by
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ht
  have ex : ∃ i, r102GridPin k i = t := ⟨i,hi⟩
  simp only [r102GridIndex,r102GridRail,dif_pos ex]

theorem r102_grid_pin_Ioc (k : ℕ) {t : ℝ} (ht : t ∈ r102GridPinSet k) :
    t ∈ Ioc (0:ℝ) 1 := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
  refine ⟨by unfold r102GridPin; positivity,?_⟩
  unfold r102GridPin
  rw [div_le_iff₀ (by positivity),one_mul,add_le_add_iff_right]
  exact_mod_cast (Nat.le_of_lt_succ i.isLt)

theorem r102_grid_time_eq (β : ℝ) (k : ℕ) {t : ℝ} (ht : t ∈ r102GridPinSet k) :
    atUnit β t = β*t := by
  have a := r102_grid_pin_Ioc k ht
  simp [atUnit,min_eq_left a.2,max_eq_right a.1.le]

/-- Edge labels follow the ordered pins and retain the wrap bond. The
same endpoints need not be distinct labels (e.g. the two-pin ring). -/
noncomputable def r102BackboneEdges (β : ℝ) (k : ℕ) (u : ℝ) :
    ℝ → List ℝ → List ((Fin (k+1) × Fin (k+1)) × ℝ)
  | a,[] => [((r102GridIndex k a,r102GridIndex k u),β+atUnit β u-atUnit β a)]
  | a,b::l => ((r102GridIndex k a,r102GridIndex k b),atUnit β b-atUnit β a) ::
      r102BackboneEdges β k u b l

def r102BackbonePref (Γ : ℝ) {k : ℕ} (edges : List ((Fin (k+1) × Fin (k+1)) × ℝ)) : ℝ :=
  (edges.map (fun e => r102PinPref Γ e.2)).prod

def r102BackboneAction (Γ : ℝ) {k : ℕ} (edges : List ((Fin (k+1) × Fin (k+1)) × ℝ))
    (σ : R102GridStates k) : ℝ :=
  (edges.map (fun e => r102PinJ Γ e.2 *
    (r102GridSign k σ e.1.1 * r102GridSign k σ e.1.2))).sum

theorem r102_backbone_duration_pos {β : ℝ} (hb : 0 < β) (k : ℕ)
    {u a : ℝ} (hu : u ∈ r102GridPinSet k) (ha : a ∈ r102GridPinSet k) {l : List ℝ}
    (hl : ∀ b ∈ l, b ∈ r102GridPinSet k) (ho : (a::l).Pairwise (· < ·)) :
    ∀ e ∈ r102BackboneEdges β k u a l, 0 < e.2 := by
  induction l generalizing a with
  | nil =>
    intro e he
    have es : e = ((r102GridIndex k a,r102GridIndex k u),β+atUnit β u-atUnit β a) :=
      List.mem_singleton.mp he
    rw [es,r102_grid_time_eq β k hu,r102_grid_time_eq β k ha]
    have up : 0 < β*u := mul_pos hb (r102_grid_pin_Ioc k hu).1
    have ap : β*a ≤ β := mul_le_of_le_one_right hb.le (r102_grid_pin_Ioc k ha).2
    linarith
  | cons b l ih =>
    have hbp := hl b List.mem_cons_self
    obtain ⟨ab,s⟩ := List.pairwise_cons.mp ho
    intro e he
    change e ∈ ((r102GridIndex k a,r102GridIndex k b),atUnit β b-atUnit β a) ::
      r102BackboneEdges β k u b l at he
    rcases List.mem_cons.mp he with eq | mem
    · rw [eq,r102_grid_time_eq β k hbp,r102_grid_time_eq β k ha]
      exact sub_pos.mpr (mul_lt_mul_of_pos_left (ab b List.mem_cons_self) hb)
    · have htail : ∀ c ∈ l, c ∈ r102GridPinSet k := fun c hc => hl c (List.mem_cons_of_mem b hc)
      exact ih hbp htail s e mem

theorem r102_backbone_pref_pos {Γ : ℝ} (hg : 0 < Γ) {k : ℕ}
    (edges : List ((Fin (k+1) × Fin (k+1)) × ℝ)) (h : ∀ e ∈ edges, 0 < e.2) :
    0 < r102BackbonePref Γ edges := by
  induction edges with
  | nil => simp [r102BackbonePref]
  | cons e l ih =>
    rw [r102BackbonePref,List.map_cons,List.prod_cons]
    exact mul_pos (r102_pin_pref_pos hg (h e List.mem_cons_self))
      (ih (fun a ha => h a (List.mem_cons_of_mem e ha)))

theorem r102_backbone_chain_Ising {Γ β : ℝ} (hg : 0 < Γ) (hb : 0 < β) (k : ℕ)
    (σ : R102GridStates k) {u a : ℝ} (hu : u ∈ r102GridPinSet k) (ha : a ∈ r102GridPinSet k)
    {l : List ℝ} (hl : ∀ b ∈ l, b ∈ r102GridPinSet k) (ho : (a::l).Pairwise (· < ·)) :
    let E := r102BackboneEdges β k u a l
    r102OrdPinChain Γ (β+atUnit β u) (r102GridRail k σ u)
      (atUnit β a) (r102GridRail k σ a)
      (l.map (fun t => (atUnit β t,r102GridRail k σ t))) =
      ((r102BackbonePref Γ E * Real.exp (r102BackboneAction Γ E σ) : ℝ) : ℂ) := by
  induction l generalizing a with
  | nil =>
    have p := r102_backbone_duration_pos hb k hu ha hl ho
      ((r102GridIndex k a,r102GridIndex k u),β+atUnit β u-atUnit β a) List.mem_cons_self
    simp only [List.map_nil,r102OrdPinChain,r102_exact_site_arc,r102BackboneEdges,
      r102BackbonePref,List.map_cons,List.prod_cons,List.prod_nil,mul_one,r102BackboneAction,
      List.sum_cons,List.sum_nil,add_zero]
    rw [r102_grid_rail_index k σ ha,r102_grid_rail_index k σ hu,r102_free_Ising_bond hg p]
    rfl
  | cons b l ih =>
    have hbp := hl b List.mem_cons_self
    obtain ⟨ab,s⟩ := List.pairwise_cons.mp ho
    have p := r102_backbone_duration_pos hb k hu ha hl ho
      ((r102GridIndex k a,r102GridIndex k b),atUnit β b-atUnit β a) List.mem_cons_self
    have htail : ∀ c ∈ l, c ∈ r102GridPinSet k := fun c hc => hl c (List.mem_cons_of_mem b hc)
    simp only [List.map_cons,r102OrdPinChain,r102_exact_site_arc,r102BackboneEdges,
      r102BackbonePref,List.prod_cons,r102BackboneAction,List.sum_cons]
    rw [ih hbp htail s,r102_grid_rail_index k σ ha,r102_grid_rail_index k σ hbp,
      r102_free_Ising_bond hg p,Real.exp_add]
    simp only [r102GridSign,SK.s,r102BackbonePref,r102BackboneAction,Complex.ofReal_mul]
    ring

theorem r102_sort_grid_mem (k : ℕ) {t : ℝ} (h : t ∈ (r102GridPinSet k).sort (· ≤ ·)) :
    t ∈ r102GridPinSet k := by simpa only [Finset.mem_sort] using h

theorem r102_sorted_grid_strict (k : ℕ) :
    ((r102GridPinSet k).sort (· ≤ ·)).Pairwise (· < ·) := by
  have h := (r102GridPinSet k).pairwise_sort (· ≤ ·)
  have d := (r102GridPinSet k).sort_nodup (· ≤ ·)
  exact (h.and d).imp (fun p => lt_of_le_of_ne p.1 p.2)

theorem r102_sorted_grid_nonempty (k : ℕ) :
    ∃ u l, (r102GridPinSet k).sort (· ≤ ·) = u::l := by
  have a : r102GridPin k 0 ∈ r102GridPinSet k :=
    Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
  have q : r102GridPin k 0 ∈ (r102GridPinSet k).sort (· ≤ ·) := by
    simpa only [Finset.mem_sort] using a
  generalize e : (r102GridPinSet k).sort (· ≤ ·) = l at q ⊢
  cases l with
  | nil => simp at q
  | cons x l => exact ⟨x,l,rfl⟩

variable {Γ β : ℝ}

/-- Actual original pin-vector mass is exactly an Ising backbone,
up to the positive configuration-independent normalizer. -/
theorem r102_grid_base_Ising (hg : 0 < Γ) (hb : 0 < β) (k : ℕ)
    {u : ℝ} {l : List ℝ} (hs : (r102GridPinSet k).sort (· ≤ ·) = u::l) :
    let E := r102BackboneEdges β k u u l
    ∃ c : ℝ, 0 < c ∧ ∀ σ, (r102GridLaw Γ β k).real {σ} =
      c*Real.exp (r102BackboneAction Γ E σ) := by
  have hu : u ∈ r102GridPinSet k := r102_sort_grid_mem k (by rw [hs]; exact List.mem_cons_self)
  have hl : ∀ b ∈ l, b ∈ r102GridPinSet k := fun b h => r102_sort_grid_mem k
    (by rw [hs]; exact List.mem_cons_of_mem u h)
  have ho : (u::l).Pairwise (· < ·) := by rw [← hs]; exact r102_sorted_grid_strict k
  let E := r102BackboneEdges β k u u l
  let c := r102BackbonePref Γ E / (2 * Real.cosh (β*Γ))
  have d : 0 < 2 * Real.cosh (β*Γ) := mul_pos (by norm_num) (Real.cosh_pos _)
  refine ⟨c,div_pos (r102_backbone_pref_pos hg E
    (r102_backbone_duration_pos hb k hu hu hl ho)) d,fun σ => ?_⟩
  apply Complex.ofReal_injective
  rw [r102_grid_atom_cycle hg.le hb k σ hs,r102_backbone_chain_Ising hg hb k σ hu hu hl ho]
  simp only [c,← Complex.ofReal_div]
  congr 1
  ring

end SK
end
end

/- Upstream SKCurrentCharge.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
namespace SK.RandomCurrent

variable {V E : Type*} [DecidableEq V] [Fintype E]

/-- Mod-two sources, with two incidences per unoriented edge. Parallel
    labels remain separate and a loop cancels at its own vertex. -/
def pairSource (x y : V) (v : V) : ZMod 2 :=
  (if v=x then 1 else 0)+(if v=y then 1 else 0)

def sources (s t : E→V) (c : E→ZMod 2) (v : V) : ZMod 2 :=
  ∑ e, c e * pairSource (s e) (t e) v

theorem modtwo_cancel (a : ZMod 2) : a+a=0 := by
  rw [← two_mul,show (2 : ZMod 2)=0 by decide,zero_mul]

theorem pair_swap (x y : V) : pairSource x y = pairSource y x := by
  funext v
  exact add_comm _ _

theorem pair_same (x : V) : pairSource x x=0 := by
  funext v
  exact modtwo_cancel _

theorem pair_concat (x y z : V) : pairSource x y+pairSource y z=pairSource x z := by
  funext v
  let a : ZMod 2 := if v=x then 1 else 0
  let b : ZMod 2 := if v=y then 1 else 0
  let c : ZMod 2 := if v=z then 1 else 0
  change (a+b)+(b+c)=a+c
  calc
    _ = a+(b+b)+c := by abel
    _ = _ := by rw [modtwo_cancel,add_zero]

theorem sources_add (s t : E→V) (a b : E→ZMod 2) :
    sources s t (a+b)=sources s t a+sources s t b := by
  funext v
  simp [sources,add_mul,sum_add_distrib]

theorem sources_zero (s t : E→V) : sources s t (0 : E→ZMod 2)=0 := by
  funext v
  simp [sources]

theorem source_one_copy [DecidableEq E] (s t : E→V) (e : E) :
    sources s t (fun i=>if i=e then 1 else 0)=pairSource (s e) (t e) := by
  funext v
  simp [sources,ite_mul]

/-- A path of active common colored copies. We permit walks and use
    mod-two path toggling, so a repeat is canceled, not double-toggled. -/
inductive CommonWalk (s t : E→V) : V → V → Type _
  | nil (x : V) : CommonWalk s t x x
  | fwd {y : V} (e : E) (w : CommonWalk s t (t e) y) : CommonWalk s t (s e) y
  | rev {y : V} (e : E) (w : CommonWalk s t (s e) y) : CommonWalk s t (t e) y

noncomputable def pathToggle [DecidableEq E] {s t : E→V} {x y : V} :
    CommonWalk s t x y → E→ZMod 2
  | .nil _ => 0
  | .fwd e w => (fun i=>if i=e then 1 else 0) + pathToggle w
  | .rev e w => (fun i=>if i=e then 1 else 0) + pathToggle w

theorem path_sources [DecidableEq E] {s t : E→V} {x y : V} (w : CommonWalk s t x y) :
    sources s t (pathToggle w)=pairSource x y := by
  induction w with
  | nil x => rw [pathToggle,sources_zero,pair_same]
  | fwd e w ih => rw [pathToggle,sources_add,source_one_copy,ih,pair_concat]
  | rev e w ih => rw [pathToggle,sources_add,source_one_copy,ih,pair_swap (s e) (t e),pair_concat]

omit [Fintype E] in
theorem toggle_twice (a p : E→ZMod 2) : (a+p)+p=a := by
  funext e
  simp only [Pi.add_apply,add_assoc,modtwo_cancel,add_zero]

/-- Fixed-label switching gives an exact bijection of the source
    fibers, not a comparison after replacing the model or weights. -/
def switchFibers [DecidableEq E] (s t : E→V) {x y : V} (w : CommonWalk s t x y)
    (A : V→ZMod 2) :
    {c : E→ZMod 2 // sources s t c=A} ≃
      {c : E→ZMod 2 // sources s t c=A+pairSource x y} where
  toFun c := ⟨c.1+pathToggle w, by rw [sources_add,c.2,path_sources]⟩
  invFun c := ⟨c.1+pathToggle w, by rw [sources_add,c.2,path_sources,toggle_twice]⟩
  left_inv c := Subtype.ext (toggle_twice c.1 (pathToggle w))
  right_inv c := Subtype.ext (toggle_twice c.1 (pathToggle w))

theorem switch_count [DecidableEq E] (s t : E→V) {x y : V}
    (w : CommonWalk s t x y) (A : V→ZMod 2) :
    Nat.card {c : E→ZMod 2 // sources s t c=A} =
      Nat.card {c : E→ZMod 2 // sources s t c=A+pairSource x y} :=
  Nat.card_congr (switchFibers s t w A)

/-- Weighted finite-label switching; for random currents the
    distinguished copies at fixed combined multiplicity all have
    the same weight. States explicitly the exact required weight
    invariance so there is no unjustified unweighted substitution. -/
theorem switch_weighted_sum [DecidableEq E] (s t : E→V) {x y : V}
    (w : CommonWalk s t x y) (A : V→ZMod 2) (W : (E→ZMod 2)→ℝ)
    (hW : ∀ c, W (c+pathToggle w)=W c) :
    (∑ c : E→ZMod 2, if sources s t c=A then W c else 0) =
      ∑ c : E→ZMod 2, if sources s t c=A+pairSource x y then W c else 0 := by
  let e : Equiv.Perm (E→ZMod 2) := (show Function.Involutive (fun c=>c+pathToggle w) from
    fun c=>toggle_twice c _).toPerm
  calc
    _ = ∑ c : E→ZMod 2, if sources s t (e c)=A then W (e c) else 0 :=
      (Equiv.sum_comp e _).symm
    _ = _ := by
      apply sum_congr rfl
      intro c hc
      change (if sources s t (c+pathToggle w)=A then W (c+pathToggle w) else 0) = _
      rw [sources_add,path_sources,hW]
      congr 1
      apply propext
      constructor
      · intro h
        have h' := congrArg (fun a : V→ZMod 2=>a+pairSource x y) h
        rw [toggle_twice] at h'
        exact h'
      · intro h
        rw [h,toggle_twice]

/-- After deleting the designated extra copy u-v, switch along a
    common walk x-u. The red/weak sources are x-u; the resulting
    blue/strong sources are v-y. This is the exact first-excess
    source algebra, including coincident endpoints. -/
theorem first_excess_sources [DecidableEq E] (s t : E→V) {x u v y : V}
    (w : CommonWalk s t x u) (red blue : E→ZMod 2)
    (hred : sources s t red=0)
    (hblue : sources s t blue=pairSource x y+pairSource u v) :
    sources s t (red+pathToggle w)=pairSource x u ∧
      sources s t (blue+pathToggle w)=pairSource v y := by
  rw [sources_add,hred,path_sources,zero_add,sources_add,hblue,path_sources]
  refine ⟨rfl,?_⟩
  calc
    _ = (pairSource y x+pairSource x u)+pairSource u v := by rw [pair_swap x y]; abel
    _ = pairSource y v := by rw [pair_concat,pair_concat]
    _ = _ := pair_swap _ _

end SK.RandomCurrent
end
end

/- Upstream SKCurrentSpinOrthogonality.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators
namespace SK.RandomCurrent

def sign (b : Bool) : ℝ := if b then -1 else 1

theorem sign_square (b : Bool) : (sign b)^2=1 := by cases b <;> norm_num [sign]

theorem sign_flip (b : Bool) : sign (!b)= -sign b := by cases b <;> norm_num [sign]

theorem char_mul (b : Bool) (x y : ZMod 2) :
    sign b ^ (x+y).val = sign b ^ x.val * sign b ^ y.val := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have hxc : x.val=0 ∨ x.val=1 := by omega
  have hyc : y.val=0 ∨ y.val=1 := by omega
  rw [ZMod.val_add]
  rcases hxc with hx|hx <;> rcases hyc with hy|hy <;> cases b <;> norm_num [sign,hx,hy]

variable {V : Type*} [Fintype V] [DecidableEq V]

def character (A : V→ZMod 2) (σ : V→Bool) : ℝ := ∏ v, sign (σ v)^(A v).val

omit [DecidableEq V] in
theorem character_add (A B : V→ZMod 2) (σ : V→Bool) :
    character (A+B) σ = character A σ*character B σ := by
  simp only [character,Pi.add_apply,char_mul,prod_mul_distrib]

omit [DecidableEq V] in
theorem character_zero (σ : V→Bool) : character 0 σ=1 := by simp [character]

theorem character_pair (x y : V) (σ : V→Bool) :
    character (pairSource x y) σ=sign (σ x)*sign (σ y) := by
  let atom := fun (u v:V)=>if v=u then (1:ZMod 2) else 0
  change character (atom x+atom y) σ=_
  rw [character_add]
  have h (u:V) : character (atom u) σ=sign (σ u) := by
    rw [character,← prod_erase_mul _ _ (mem_univ u)]
    have hp : (∏ v ∈ univ.erase u, sign (σ v)^(atom u v).val)=1 := by
      apply prod_eq_one
      intro v hv
      simp [atom,ne_of_mem_erase hv]
    rw [hp]
    simp [atom,ZMod.val_one]
  rw [h,h]

def flipSite (u : V) (σ : V→Bool) : V→Bool :=
  Function.update σ u (!σ u)

omit [Fintype V] in
theorem flipSite_involutive (u : V) : Function.Involutive (flipSite u) := by
  intro σ
  funext v
  by_cases h : v=u
  · subst v; simp [flipSite]
  · simp [flipSite,Function.update_of_ne h]

theorem character_flip (u : V) (A : V→ZMod 2) (hu : A u=1) (σ : V→Bool) :
    character A (flipSite u σ)= -character A σ := by
  rw [character,character,← prod_erase_mul _ _ (mem_univ u),
    ← prod_erase_mul _ _ (mem_univ u),hu]
  have hp : (∏ v ∈ univ.erase u, sign (flipSite u σ v)^(A v).val) =
      ∏ v ∈ univ.erase u, sign (σ v)^(A v).val := by
    apply prod_congr rfl
    intro v hv
    rw [flipSite,Function.update_of_ne (ne_of_mem_erase hv)]
  rw [hp]
  simp [flipSite,ZMod.val_one,sign_flip]

/-- Orthogonality of the physical finite-spin sign tests. In the
    parity expansion this kills exactly the wrong source sets. -/
theorem spin_orthogonality (A : V→ZMod 2) :
    (∑ σ : V→Bool, character A σ) =
      if A=0 then (Fintype.card (V→Bool):ℝ) else 0 := by
  classical
  split
  · next h => simp [h,character_zero]
  · next h =>
    obtain ⟨u,hu⟩ : ∃ u,A u≠0 := by
      by_contra! k
      apply h
      funext u
      exact k u
    have hu1 : A u=1 := by
      generalize he : A u=q at hu ⊢
      fin_cases q
      · exact False.elim (hu rfl)
      · rfl
    let e : Equiv.Perm (V→Bool) := (flipSite_involutive u).toPerm
    have he : (∑ σ : V→Bool, character A (e σ)) =
        ∑ σ : V→Bool, character A σ := Equiv.sum_comp e (character A)
    change (∑ σ : V→Bool, character A (flipSite u σ)) =
      ∑ σ : V→Bool, character A σ at he
    simp_rw [character_flip u A hu1,sum_neg_distrib] at he
    linarith

end SK.RandomCurrent
end
end

/- Upstream SKCurrentWeights.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators
namespace SK.RandomCurrent

/-- The exact single labeled edge weight in the current expansion. -/
def edgeWeight (J : ℝ) (n : ℕ) : ℝ := J^n/(n.factorial:ℝ)

theorem edgeWeight_nonneg {J : ℝ} (hJ : 0≤J) (n : ℕ) :
    0≤edgeWeight J n := by unfold edgeWeight; positivity

/-- Peeling one designated copy supplies its intensity, and only
    drops the inverse multiplicity in the eventual upper bound. -/
theorem peel_weight (J : ℝ) (n : ℕ) :
    ((n:ℝ)+1)*edgeWeight J (n+1)=J*edgeWeight J n := by
  have h0 : (n.factorial:ℝ)≠0 := by positivity
  have h1 : (n:ℝ)+1≠0 := by positivity
  unfold edgeWeight
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  field_simp

theorem peel_bound {J : ℝ} (hJ : 0≤J) (n : ℕ) :
    edgeWeight J (n+1)≤J*edgeWeight J n := by
  rw [← peel_weight]
  exact le_mul_of_one_le_left (edgeWeight_nonneg hJ _) (le_add_of_nonneg_left (Nat.cast_nonneg _))

private theorem factorial_split_term (J D : ℝ) {n k : ℕ} (hk : k≤n) :
    (J^k*D^(n-k)*(n.choose k:ℝ))/(n.factorial:ℝ)
      =edgeWeight J k*edgeWeight D (n-k) := by
  have hN : (n.factorial:ℝ)≠0 := by positivity
  have hK : (k.factorial:ℝ)≠0 := by positivity
  have hB : ((n-k).factorial:ℝ)≠0 := by positivity
  have hC : (n.choose k:ℝ)*(k.factorial:ℝ)*((n-k).factorial:ℝ)=(n.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hRatio : (n.choose k:ℝ)/(n.factorial:ℝ)
      =1/((k.factorial:ℝ)*((n-k).factorial:ℝ)) := by
    apply (div_eq_div_iff hN (mul_ne_zero hK hB)).mpr
    simpa only [one_mul,mul_assoc] using hC
  calc
    _ = J^k*D^(n-k)*((n.choose k:ℝ)/(n.factorial:ℝ)) := by ring
    _ = _ := by rw [hRatio]; unfold edgeWeight; ring

/-- Exact recombination of the common and excess labels at one edge.
    No truncation or asymptotic equality of J and L is used. -/
theorem split_weight (L D : ℝ) (n : ℕ) :
    edgeWeight (L+D) n =
      ∑ k ∈ range (n+1), edgeWeight L k*edgeWeight D (n-k) := by
  unfold edgeWeight at ⊢
  rw [add_pow,sum_div]
  apply sum_congr rfl
  intro k hk
  exact factorial_split_term L D (Nat.lt_succ_iff.mp (mem_range.mp hk))

end SK.RandomCurrent
end
end

/- Upstream SKCurrentIsingExpansion.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
namespace SK.RandomCurrent

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def subsetSource (s t : E→V) (I : Finset E) : V→ZMod 2 :=
  ∑ e ∈ I,pairSource (s e) (t e)

def parityWeight (J : E→ℝ) (I : Finset E) : ℝ :=
  (∏ e ∈ I,Real.sinh (J e)) * ∏ e ∈ Iᶜ,Real.cosh (J e)

def isingSpinSum (s t : E→V) (J : E→ℝ) (A : V→ZMod 2) : ℝ :=
  ∑ σ : V→Bool,character A σ * Real.exp (∑ e,J e*(sign (σ (s e))*sign (σ (t e))))

theorem one_bond_exp (J : ℝ) (b c : Bool) :
    Real.exp (J*(sign b*sign c)) = Real.sinh J*(sign b*sign c)+Real.cosh J := by
  cases b <;> cases c <;> simp only [sign,if_true,if_false,Bool.false_eq_true,
    mul_one,mul_neg,neg_neg]
  all_goals
    simp only [Real.sinh_eq,Real.cosh_eq]
    ring

omit [Fintype E] in
theorem subset_character (s t : E→V) (I : Finset E) (σ : V→Bool) :
    character (subsetSource s t I) σ = ∏ e ∈ I,sign (σ (s e))*sign (σ (t e)) := by
  induction I using Finset.induction_on with
  | empty => simp [subsetSource,character_zero]
  | @insert e I he ih =>
    rw [subsetSource,sum_insert he,character_add,character_pair,prod_insert he]
    exact congrArg (fun x=>sign (σ (s e))*sign (σ (t e))*x) ih

/-- Finite-edge Ising Gibbs density in its exact parity expansion.
    Every original edge label, including parallel copies, is kept. -/
theorem ising_expansion (s t : E→V) (J : E→ℝ) (σ : V→Bool) :
    Real.exp (∑ e,J e*(sign (σ (s e))*sign (σ (t e)))) =
      ∑ I : Finset E,parityWeight J I*character (subsetSource s t I) σ := by
  rw [Real.exp_sum]
  simp_rw [one_bond_exp]
  rw [Fintype.prod_add]
  apply sum_congr rfl
  intro I _
  rw [parityWeight,subset_character,prod_mul_distrib]
  ring

omit [Fintype V] [DecidableEq V] in
theorem source_add_zero_iff (A B : V→ZMod 2) : A+B=0 ↔ B=A := by
  constructor
  · intro h
    calc
      B = (B+A)+A := (toggle_twice B A).symm
      _ = A := by rw [add_comm B A,h,zero_add]
  · intro h
    subst B
    exact by funext v; exact modtwo_cancel (A v)

/-- Spin summation exactly enforces the boundary/source constraint.
    This is the genuine zero-field finite Ising expansion, prior to
    rewriting its parity weights as factorial current sums. -/
theorem ising_source_expansion (s t : E→V) (J : E→ℝ) (A : V→ZMod 2) :
    isingSpinSum s t J A =
      (Fintype.card (V→Bool):ℝ) *
        ∑ I : Finset E,if subsetSource s t I=A then parityWeight J I else 0 := by
  unfold isingSpinSum
  simp_rw [ising_expansion,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro I _
  have eq :
      (∑ σ : V→Bool, character A σ *
        (parityWeight J I*character (subsetSource s t I) σ)) =
        parityWeight J I * ∑ σ : V→Bool, character (A+subsetSource s t I) σ := by
    rw [mul_sum]
    apply sum_congr rfl
    intro σ _
    rw [character_add]
    ring
  simp only [eq,spin_orthogonality,source_add_zero_iff]
  split <;> simp [mul_comm]

theorem parity_even_series (J : ℝ) :
    (∑' n,edgeWeight J (2*n))=Real.cosh J :=
  (Real.hasSum_cosh J).tsum_eq

theorem parity_odd_series (J : ℝ) :
    (∑' n,edgeWeight J (2*n+1))=Real.sinh J :=
  (Real.hasSum_sinh J).tsum_eq

end SK.RandomCurrent
end
end

/- Upstream SKCurrentProductSum.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
open scoped ENNReal
namespace SK.RandomCurrent

universe u

/-- Tonelli over the true independent nonnegative edge-count weights,
    for a finite labeled edge set and without a uniform truncation. -/
theorem edge_product_tsum (E : Type u) [Fintype E] (F : E→ℕ→ℝ≥0∞) :
    (∑' n : E→ℕ, ∏ e, F e (n e)) = ∏ e, ∑' k, F e k := by
  revert F
  refine Fintype.induction_empty_option
    (P:=fun (ι : Type u) [Fintype ι] =>
      ∀ W : ι→ℕ→ℝ≥0∞, (∑' n : ι→ℕ, ∏ e, W e (n e)) = ∏ e, ∑' k, W e k) ?_ ?_ ?_ E
  · intro α β hβ e hα W
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    let ep : (β→ℕ) ≃ (α→ℕ) := Equiv.arrowCongr e.symm (Equiv.refl ℕ)
    have he (n : β→ℕ) : (∏ a : α, W (e a) (ep n a)) = ∏ b : β,W b (n b) :=
      Equiv.prod_comp e (fun b=>W b (n b))
    calc
      _ = ∑' n : β→ℕ, ∏ a : α,W (e a) (ep n a) := by simp_rw [he]
      _ = ∑' n : α→ℕ, ∏ a : α,W (e a) (n a) := Equiv.tsum_eq ep (fun n : α→ℕ=>∏ a : α,W (e a) (n a))
      _ = ∏ a : α,∑' k,W (e a) k := hα _
      _ = _ := Equiv.prod_comp e (fun b : β=>∑' k : ℕ,W b k)
  · intro W
    let _ : Unique (PEmpty.{u}→ℕ) :=
      { default := fun _=>0, uniq := fun f=>funext fun t=>PEmpty.elim t }
    simp
  · intro α hα ih W
    let ep : (Option α→ℕ) ≃ ℕ × (α→ℕ) := Equiv.piOptionEquivProd
    rw [← Equiv.tsum_eq ep.symm]
    have eq (p : ℕ × (α→ℕ)) :
        (∏ e : Option α,W e (ep.symm p e)) = W none p.1*(∏ e : α,W (some e) (p.2 e)) := by
      rw [Fintype.prod_option]
      rfl
    simp_rw [eq]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left,ih]
    rw [ENNReal.tsum_mul_right,Fintype.prod_option]

end SK.RandomCurrent
end
end

/- Upstream SKCurrentFactorialExpansion.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
open scoped ENNReal
namespace SK.RandomCurrent

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def oddEdges (n : E→ℕ) : Finset E := univ.filter (fun e=>n e%2=1)

def countSource (s t : E→V) (n : E→ℕ) := sources s t (fun e=>(n e:ZMod 2))

def oddCountEquiv : (E→ℕ) ≃ Finset E × (E→ℕ) where
  toFun n := (oddEdges n,fun e=>n e/2)
  invFun w := fun e=>2*w.2 e+(if e∈w.1 then 1 else 0)
  left_inv n := by
    funext e
    simp only [oddEdges,mem_filter,mem_univ,true_and]
    split <;> omega
  right_inv w := by
    apply Prod.ext
    · ext e
      change e∈oddEdges (fun z=>2*w.2 z+(if z∈w.1 then 1 else 0)) ↔ e∈w.1
      simp only [oddEdges,mem_filter,mem_univ,true_and]
      by_cases h : e∈w.1 <;> simp [h,Nat.add_mod]
    · funext e
      change (2*w.2 e+(if e∈w.1 then 1 else 0))/2=w.2 e
      by_cases h : e∈w.1 <;> simp only [h,if_true,if_false] <;> omega

omit [Fintype V] [DecidableEq E] in
theorem parity_source_exact (s t : E→V) (n : E→ℕ) :
    countSource s t n = subsetSource s t (oddEdges n) := by
  funext v
  simp only [countSource,sources,subsetSource,Finset.sum_apply,oddEdges,sum_filter]
  apply sum_congr rfl
  intro e _
  rw [← ZMod.natCast_mod (n e) 2]
  rcases Nat.mod_two_eq_zero_or_one (n e) with h|h <;> simp [h]

def currentPartition (s t : E→V) (J : E→ℝ) (A : V→ZMod 2) : ℝ≥0∞ :=
  ∑' n : E→ℕ, if countSource s t n=A then
    ∏ e, ENNReal.ofReal (edgeWeight (J e) (n e)) else 0

lemma factorial_parity_mass {J : ℝ} (hJ : 0≤J) (b : Bool) :
    (∑' n,ENNReal.ofReal (edgeWeight J (2*n+(if b then 1 else 0)))) =
      ENNReal.ofReal (if b then Real.sinh J else Real.cosh J) := by
  cases b
  · simp only [Bool.false_eq_true,if_false,add_zero]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n=>edgeWeight_nonneg hJ (2*n))
      (Real.hasSum_cosh J).summable,parity_even_series]
  · simp only [if_true]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n=>edgeWeight_nonneg hJ (2*n+1))
      (Real.hasSum_sinh J).summable,parity_odd_series]

lemma parityWeight_nonneg {J : E→ℝ} (hJ : ∀ e, 0≤J e) (I : Finset E) :
    0≤parityWeight J I := by
  unfold parityWeight
  exact mul_nonneg (prod_nonneg fun e _=>(Real.sinh_nonneg_iff).mpr (hJ e))
    (prod_nonneg fun e _=>(Real.cosh_pos _).le)

lemma parity_sector_tsum {J : E→ℝ} (hJ : ∀ e, 0≤J e) (I : Finset E) :
    (∑' k : E→ℕ,∏ e,ENNReal.ofReal (edgeWeight (J e) (2*k e+(if e∈I then 1 else 0)))) =
      ENNReal.ofReal (parityWeight J I) := by
  rw [edge_product_tsum E (fun e n=>ENNReal.ofReal (edgeWeight (J e) (2*n+(if e∈I then 1 else 0))))]
  have eq (e : E) : (∑' n,ENNReal.ofReal (edgeWeight (J e) (2*n+(if e∈I then 1 else 0)))) =
      ENNReal.ofReal (if e∈I then Real.sinh (J e) else Real.cosh (J e)) := by
    by_cases he : e∈I
    · simpa [he] using factorial_parity_mass (hJ e) true
    · simpa [he] using factorial_parity_mass (hJ e) false
  simp_rw [eq,apply_ite ENNReal.ofReal]
  rw [prod_ite,parityWeight,ENNReal.ofReal_mul (prod_nonneg fun e _=>(Real.sinh_nonneg_iff).mpr (hJ e))]
  congr 1
  · rw [ENNReal.ofReal_prod_of_nonneg (fun e _=>(Real.sinh_nonneg_iff).mpr (hJ e))]
    simp
  · rw [ENNReal.ofReal_prod_of_nonneg (fun e _=>(Real.cosh_pos _).le)]
    congr 1
    ext e
    simp

/-- Exact countable factorial-current partition for the original
    finite Ising parity partition. Source, not a classical surrogate,
    determines which labeled current counts survive. -/
theorem factorial_current_partition (s t : E→V) {J : E→ℝ}
    (hJ : ∀ e, 0≤J e) (A : V→ZMod 2) :
    currentPartition s t J A =
      ∑ I : Finset E,if subsetSource s t I=A then ENNReal.ofReal (parityWeight J I) else 0 := by
  unfold currentPartition
  rw [← Equiv.tsum_eq (oddCountEquiv (E:=E)).symm]
  have hS (w : Finset E × (E→ℕ)) : countSource s t (oddCountEquiv.symm w)=subsetSource s t w.1 := by
    rw [parity_source_exact]
    exact congrArg (fun w : Finset E × (E→ℕ)=>subsetSource s t w.1)
      ((oddCountEquiv (E:=E)).apply_symm_apply w)
  simp_rw [hS]
  rw [ENNReal.tsum_prod',tsum_fintype]
  apply sum_congr rfl
  intro I _
  by_cases hI : subsetSource s t I=A
  · simp only [hI,if_true]
    exact parity_sector_tsum hJ I
  · simp [hI]

end SK.RandomCurrent
end
end

/- Upstream SKCurrentGhostSpin.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
namespace SK.RandomCurrent

variable {V E : Type*}

def ghostCoordinates (τ : Option V→Bool) : Bool × (V→Bool) :=
  (τ none,fun x=>Bool.xor (τ none) (τ (some x)))

def ghostAssemble (u : Bool × (V→Bool)) : Option V→Bool
  | none => u.1
  | some x => Bool.xor u.1 (u.2 x)

def ghostEquiv : (Option V→Bool) ≃ Bool × (V→Bool) where
  toFun := ghostCoordinates
  invFun := ghostAssemble
  left_inv τ := by
    funext x
    cases x with
    | none => rfl
    | some x =>
      change Bool.xor (τ none) (Bool.xor (τ none) (τ (some x)))=τ (some x)
      cases τ none <;> cases τ (some x) <;> rfl
  right_inv u := by
    apply Prod.ext
    · rfl
    · funext x
      change Bool.xor u.1 (Bool.xor u.1 (u.2 x))=u.2 x
      cases u.1 <;> cases u.2 x <;> rfl

theorem sign_xor (a b : Bool) : sign (Bool.xor a b)=sign a*sign b := by
  cases a <;> cases b <;> norm_num [sign]

theorem ghost_bond (u : Bool × (V→Bool)) (x y : V) :
    sign (ghostAssemble u (some x))*sign (ghostAssemble u (some y)) =
      sign (u.2 x)*sign (u.2 y) := by
  change sign (Bool.xor u.1 (u.2 x))*sign (Bool.xor u.1 (u.2 y))=_
  rw [sign_xor,sign_xor]
  calc
    _ = sign u.1^2*(sign (u.2 x)*sign (u.2 y)) := by ring
    _ = _ := by rw [sign_square,one_mul]

theorem ghost_magnetization (u : Bool × (V→Bool)) (x : V) :
    sign (ghostAssemble u none)*sign (ghostAssemble u (some x)) = sign (u.2 x) := by
  change sign u.1 * sign (Bool.xor u.1 (u.2 x)) = _
  rw [sign_xor,← mul_assoc,← sq,sign_square,one_mul]

variable [Fintype V] [Fintype E]

def biasedAction (s t : E→V) (J : E→ℝ) (h : V→ℝ) (σ : V→Bool) : ℝ :=
  (∑ e, J e*sign (σ (s e))*sign (σ (t e))) + ∑ x, h x*sign (σ x)

def ghostAction (s t : E→V) (J : E→ℝ) (h : V→ℝ) (τ : Option V→Bool) : ℝ :=
  (∑ e, J e*sign (τ (some (s e)))*sign (τ (some (t e)))) +
    ∑ x, h x*sign (τ none)*sign (τ (some x))

theorem ghost_action_exact (s t : E→V) (J : E→ℝ) (h : V→ℝ) (u : Bool × (V→Bool)) :
    ghostAction s t J h (ghostAssemble u)=biasedAction s t J h u.2 := by
  simp only [ghostAction,biasedAction,mul_assoc,ghost_bond,ghost_magnetization]

/-- Exact finite original Ising ghost reduction of every observable
    invariant under simultaneous flip after ghost normalization. -/
theorem ghost_sum_exact [DecidableEq V] (s t : E→V) (J : E→ℝ) (h : V→ℝ)
    (F : (V→Bool)→ℝ) :
    (∑ τ : Option V→Bool, F (ghostCoordinates τ).2 * Real.exp (ghostAction s t J h τ)) =
      2*(∑ σ : V→Bool,F σ * Real.exp (biasedAction s t J h σ)) := by
  classical
  let e := ghostEquiv (V:=V)
  rw [← Equiv.sum_comp e.symm]
  change (∑ u : Bool × (V→Bool),
    F (ghostCoordinates (ghostAssemble u)).2 * Real.exp (ghostAction s t J h (ghostAssemble u)))=_
  have eq (u : Bool × (V→Bool)) : ghostCoordinates (ghostAssemble u)=u :=
    e.apply_symm_apply u
  simp_rw [eq,ghost_action_exact,Fintype.sum_prod_type]
  simp [two_mul]

end SK.RandomCurrent
end
end

/- Upstream SKCurrentNormalizedGhost.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
open scoped ENNReal
namespace SK.RandomCurrent

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem isingSpinSum_eq_current (s t : E→V) {J : E→ℝ}
    (hJ : ∀ e,0≤J e) (A : V→ZMod 2) :
    isingSpinSum s t J A = (Fintype.card (V→Bool):ℝ) * (currentPartition s t J A).toReal := by
  rw [ising_source_expansion,factorial_current_partition s t hJ]
  congr 1
  rw [ENNReal.toReal_sum]
  · apply sum_congr rfl
    intro I _
    by_cases hI : subsetSource s t I=A
    · rw [if_pos hI,if_pos hI,ENNReal.toReal_ofReal (parityWeight_nonneg hJ I)]
    · simp [hI]
  · intro I _
    split <;> simp

def currentMoment (s t : E→V) (J : E→ℝ) (A : V→ZMod 2) : ℝ :=
  (currentPartition s t J A).toReal / (currentPartition s t J 0).toReal

theorem normalized_spin_eq_current (s t : E→V) {J : E→ℝ}
    (hJ : ∀ e,0≤J e) (A : V→ZMod 2) :
    isingSpinSum s t J A / isingSpinSum s t J 0 = currentMoment s t J A := by
  rw [isingSpinSum_eq_current s t hJ,isingSpinSum_eq_current s t hJ,currentMoment]
  exact mul_div_mul_left _ _ (by positivity : (Fintype.card (V→Bool):ℝ)≠0)

def ghostL (s : E→V) : E ⊕ V → Option V
  | .inl e => some (s e)
  | .inr _ => none

def ghostR (t : E→V) : E ⊕ V → Option V
  | .inl e => some (t e)
  | .inr x => some x

def ghostCoupling (J : E→ℝ) (h : V→ℝ) : E ⊕ V → ℝ :=
  Sum.elim J h

omit [DecidableEq V] [DecidableEq E] in
theorem ghostAction_sum_is_edges (s t : E→V) (J : E→ℝ) (h : V→ℝ)
    (τ : Option V→Bool) :
    ghostAction s t J h τ =
      ∑ e : E⊕V,ghostCoupling J h e * (sign (τ (ghostL s e))*sign (τ (ghostR t e))) := by
  rw [Fintype.sum_sum_type,ghostAction]
  simp only [ghostCoupling,ghostL,ghostR,Sum.elim_inl,Sum.elim_inr,mul_assoc]

def weightedBiasAvg (s t : E→V) (J : E→ℝ) (h : V→ℝ) (F : (V→Bool)→ℝ) : ℝ :=
  (∑ σ : V→Bool,F σ*Real.exp (biasedAction s t J h σ))/
    (∑ σ : V→Bool,Real.exp (biasedAction s t J h σ))

omit [DecidableEq E] in
theorem ghost_weighted_avg (s t : E→V) (J : E→ℝ) (h : V→ℝ) (F : (V→Bool)→ℝ) :
    weightedBiasAvg s t J h F =
      (∑ τ : Option V→Bool,F (ghostCoordinates τ).2*Real.exp (ghostAction s t J h τ))/
        (∑ τ : Option V→Bool,Real.exp (ghostAction s t J h τ)) := by
  have h0 := ghost_sum_exact s t J h (fun _=>1)
  simp only [one_mul] at h0
  have hF : (∑ τ : Option V→Bool,F (ghostCoordinates τ).2 * Real.exp (ghostAction s t J h τ)) =
        2 * ∑ σ : V→Bool,F σ * Real.exp (biasedAction s t J h σ) :=
    ghost_sum_exact s t J h F
  rw [hF,h0,weightedBiasAvg]
  exact (mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)).symm

theorem biased_bond_eq_ghost_current (s t : E→V) {J : E→ℝ} {h : V→ℝ}
    (hJ : ∀ e,0≤J e) (hh : ∀ x,0≤h x) (x y : V) :
    weightedBiasAvg s t J h (fun σ=>sign (σ x)*sign (σ y)) =
      currentMoment (ghostL s) (ghostR t) (ghostCoupling J h) (pairSource (some x) (some y)) := by
  have hg (e : E⊕V) : 0≤ghostCoupling J h e := by
    cases e with
    | inl e => exact hJ e
    | inr x => exact hh x
  rw [← normalized_spin_eq_current (ghostL s) (ghostR t) hg,ghost_weighted_avg,isingSpinSum,
    isingSpinSum]
  simp_rw [ghostAction_sum_is_edges,character_zero,one_mul]
  congr 1
  apply sum_congr rfl
  intro τ _
  rw [character_pair]
  have eq : ghostAssemble (ghostCoordinates τ)=τ := ghostEquiv.symm_apply_apply τ
  have hh := ghost_bond (ghostCoordinates τ) x y
  rw [eq] at hh
  rw [hh]

theorem biased_one_eq_ghost_current (s t : E→V) {J : E→ℝ} {h : V→ℝ}
    (hJ : ∀ e,0≤J e) (hh : ∀ x,0≤h x) (x : V) :
    weightedBiasAvg s t J h (fun σ=>sign (σ x)) =
      currentMoment (ghostL s) (ghostR t) (ghostCoupling J h) (pairSource none (some x)) := by
  have hg (e : E⊕V) : 0≤ghostCoupling J h e := by
    cases e with
    | inl e => exact hJ e
    | inr x => exact hh x
  rw [← normalized_spin_eq_current (ghostL s) (ghostR t) hg,ghost_weighted_avg,isingSpinSum,
    isingSpinSum]
  simp_rw [ghostAction_sum_is_edges,character_zero,one_mul]
  congr 1
  apply sum_congr rfl
  intro τ _
  rw [character_pair]
  have eq : ghostAssemble (ghostCoordinates τ)=τ := ghostEquiv.symm_apply_apply τ
  have hh := ghost_magnetization (ghostCoordinates τ) x
  rw [eq] at hh
  rw [hh]

def biasedConnected (s t : E→V) (J : E→ℝ) (h : V→ℝ) (x y : V) : ℝ :=
  weightedBiasAvg s t J h (fun σ=>sign (σ x)*sign (σ y)) -
    weightedBiasAvg s t J h (fun σ=>sign (σ x)) *
      weightedBiasAvg s t J h (fun σ=>sign (σ y))

/-- Exact normalized finite-spin covariance on its genuine ghost
    factorial-current partitions; no selection or tail estimate. -/
theorem biased_connected_ghost_current (s t : E→V) {J : E→ℝ} {h : V→ℝ}
    (hJ : ∀ e,0≤J e) (hh : ∀ x,0≤h x) (x y : V) :
    let M := currentMoment (ghostL s) (ghostR t) (ghostCoupling J h)
    biasedConnected s t J h x y = M (pairSource (some x) (some y)) -
      M (pairSource none (some x)) * M (pairSource none (some y)) := by
  simp only [biasedConnected,biased_bond_eq_ghost_current s t hJ hh,
    biased_one_eq_ghost_current s t hJ hh]

end SK.RandomCurrent
end
end

/- Upstream SKR102ExactFiniteIsing.lean -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK
open RandomCurrent

abbrev R102Backbone (k : ℕ) := List ((Fin (k+1) × Fin (k+1)) × ℝ)

abbrev R102BondLabels {k : ℕ} (E : R102Backbone k) :=
  Fin E.length ⊕ (Fin (k+1) × Fin (k+1))

def r102IsingLeft {k : ℕ} (E : R102Backbone k) : R102BondLabels E → Fin (k+1) :=
  Sum.elim (fun e => (E.get e).1.1) Prod.fst

def r102IsingRight {k : ℕ} (E : R102Backbone k) : R102BondLabels E → Fin (k+1) :=
  Sum.elim (fun e => (E.get e).1.2) Prod.snd

def r102IsingCoupling (Γ : ℝ) (K : Kern) {k : ℕ} (E : R102Backbone k) :
    R102BondLabels E → ℝ := Sum.elim (fun e => r102PinJ Γ (E.get e).2) (r102GridK K k)

def r102IsingBias (β h : ℝ) (k : ℕ) (i : Fin (k+1)) : ℝ := h*β * r102GridWeight k i

theorem r102_grid_list_sum {A : Type*} (l : List A) (f : A → ℝ) :
    (∑ j : Fin l.length, f (l.get j)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons v l ih =>
    change (∑ j : Fin (l.length+1), f ((v::l).get j)) = _
    rw [Fin.sum_univ_succ]
    simp

theorem r102_actual_ising_action (Γ β h : ℝ) (K : Kern) {k : ℕ}
    (E : R102Backbone k) (σ : R102GridStates k) :
    biasedAction (r102IsingLeft E) (r102IsingRight E) (r102IsingCoupling Γ K E)
      (r102IsingBias β h k) σ =
      r102BackboneAction Γ E σ + r102GridAction β h K k σ := by
  have eq (i : Fin (k+1)) : r102GridSign k σ i = RandomCurrent.sign (σ i) := rfl
  unfold biasedAction
  rw [Fintype.sum_sum_type]
  simp only [r102IsingLeft,r102IsingRight,r102IsingCoupling,Sum.elim_inl,Sum.elim_inr,
    r102IsingBias,r102GridAction,r102BackboneAction,eq]
  simp_rw [mul_assoc]
  rw [r102_grid_list_sum E (fun e => r102PinJ Γ e.2 *
    (RandomCurrent.sign (σ e.1.1) * RandomCurrent.sign (σ e.1.2)))]
  simp only [Finset.mul_sum]
  ring

theorem r102_actual_ising_coupling_nonneg {Γ : ℝ} (hg : 0 < Γ) {K : Kern}
    (hk : ∀ᵐ x ∂clock2, 0 ≤ K x) {k : ℕ} (E : R102Backbone k)
    (hE : ∀ e ∈ E, 0 < e.2) (e : R102BondLabels E) : 0 ≤ r102IsingCoupling Γ K E e := by
  cases e with
  | inl e => exact (r102_pin_J_pos hg (hE _ (List.get_mem E e))).le
  | inr e => exact r102_grid_K_nonneg hk k e

theorem r102_actual_ising_bias_nonneg {β h : ℝ} (hb : 0 ≤ β) (hh : 0 ≤ h) (k : ℕ)
    (i : Fin (k+1)) : 0 ≤ r102IsingBias β h k i :=
  mul_nonneg (mul_nonneg hh hb) (r102_grid_weight_nonneg k i)

variable {Γ β : ℝ}

/-- The actual normalized tilted quantum pin law is literally the
finite labeled Ising model used by the current library. No change of
model or continuum approximation appears in this identity. -/
theorem r102_actual_ising_normalized (hg : 0 < Γ) (hb : 0 < β) (h : ℝ) (K : Kern) (k : ℕ)
    {u : ℝ} {l : List ℝ} (hs : (r102GridPinSet k).sort (· ≤ ·) = u::l)
    (f : R102GridStates k → ℝ) :
    let E := r102BackboneEdges β k u u l
    expoE (freeLoops 1 Γ β) (r102MeshTilt β h K k) (fun p => f (r102GridSample β k p)) =
      weightedBiasAvg (r102IsingLeft E) (r102IsingRight E) (r102IsingCoupling Γ K E)
        (r102IsingBias β h k) f := by
  let E := r102BackboneEdges β k u u l
  obtain ⟨c,hc,base⟩ := r102_grid_base_Ising hg hb k hs
  change _ = weightedBiasAvg (r102IsingLeft E) (r102IsingRight E) (r102IsingCoupling Γ K E)
    (r102IsingBias β h k) f
  rw [r102_grid_normalized_projection hg.le hb,
    r102_grid_remove_common_pref Γ β h K k (r102BackboneAction Γ E) hc.ne' base]
  unfold weightedBiasAvg
  simp_rw [r102_actual_ising_action,mul_comm (f _)]

theorem r102_mesh_spin_on_cell (β : ℝ) (k : ℕ) (p : History 1) {i : Fin (k+1)} {x : ℝ}
    (hx : x ∈ r102GridCell k i) :
    r102MeshSpin β k p x = RandomCurrent.sign (r102GridSample β k p i) := by
  change roundTime k x = r102GridPin k i at hx
  rw [r102MeshSpin,hx]
  rfl

theorem r102_mesh_dyad_on_cell (β : ℝ) (k : ℕ) (p : History 1)
    {i j : Fin (k+1)} {x z : ℝ} (hx : x ∈ r102GridCell k i) (hz : z ∈ r102GridCell k j) :
    r102MeshDyad β k p (x,z) = RandomCurrent.sign (r102GridSample β k p i) *
      RandomCurrent.sign (r102GridSample β k p j) := by
  change roundTime k x = r102GridPin k i at hx
  change roundTime k z = r102GridPin k j at hz
  simp only [r102MeshDyad,overlap,Fin.sum_univ_one,Nat.cast_one,div_one,hx,hz]
  rfl

theorem r102_actual_ising_connected (hg : 0 < Γ) (hb : 0 < β) (h : ℝ) (K : Kern) (k : ℕ)
    {u : ℝ} {l : List ℝ} (hs : (r102GridPinSet k).sort (· ≤ ·) = u::l)
    {i j : Fin (k+1)} {x z : ℝ} (hx : x ∈ r102GridCell k i) (hz : z ∈ r102GridCell k j) :
    let E := r102BackboneEdges β k u u l
    r102MeshConnected Γ β h K k (x,z) =
      biasedConnected (r102IsingLeft E) (r102IsingRight E) (r102IsingCoupling Γ K E)
        (r102IsingBias β h k) i j := by
  let E := r102BackboneEdges β k u u l
  let avg := weightedBiasAvg (r102IsingLeft E) (r102IsingRight E) (r102IsingCoupling Γ K E)
    (r102IsingBias β h k)
  have d : expoE (freeLoops 1 Γ β) (r102MeshTilt β h K k)
      (fun p => r102MeshDyad β k p (x,z)) =
      avg (fun σ => RandomCurrent.sign (σ i)*RandomCurrent.sign (σ j)) := by
    calc
      _ = expoE (freeLoops 1 Γ β) (r102MeshTilt β h K k)
        (fun p => RandomCurrent.sign (r102GridSample β k p i) *
          RandomCurrent.sign (r102GridSample β k p j)) := by
          congr 1
          funext p
          exact r102_mesh_dyad_on_cell β k p hx hz
      _ = _ := r102_actual_ising_normalized hg hb h K k hs
        (fun σ => RandomCurrent.sign (σ i)*RandomCurrent.sign (σ j))
  have f {v : ℝ} {a : Fin (k+1)} (hv : v ∈ r102GridCell k a) :
      expoE (freeLoops 1 Γ β) (r102MeshTilt β h K k) (fun p => r102MeshSpin β k p v) =
        avg (fun σ => RandomCurrent.sign (σ a)) := by
    calc
      _ = expoE (freeLoops 1 Γ β) (r102MeshTilt β h K k)
          (fun p => RandomCurrent.sign (r102GridSample β k p a)) := by
        congr 1
        funext p
        exact r102_mesh_spin_on_cell β k p hv
      _ = _ := r102_actual_ising_normalized hg hb h K k hs (fun σ => RandomCurrent.sign (σ a))
  exact congrArg₂ (·-·) d (congrArg₂ (·*·) (f hx) (f hz))

theorem r102_actual_ising_zero_bias (hg : 0 < Γ) (hb : 0 < β) (K : Kern) (k : ℕ)
    {u : ℝ} {l : List ℝ} (hs : (r102GridPinSet k).sort (· ≤ ·) = u::l)
    {i j : Fin (k+1)} {x z : ℝ} (hx : x ∈ r102GridCell k i) (hz : z ∈ r102GridCell k j) :
    let E := r102BackboneEdges β k u u l
    r102MeshCov Γ β K k (x,z) =
      weightedBiasAvg (r102IsingLeft E) (r102IsingRight E) (r102IsingCoupling Γ K E)
        (fun _ => 0) (fun σ => RandomCurrent.sign (σ i)*RandomCurrent.sign (σ j)) := by
  have h : r102MeshTilt β 0 K k = r102MeshMark β K k := by
    funext p
    simp [r102MeshTilt,r102MeshBias]
  have z0 : r102IsingBias β 0 k = fun _ => 0 := by funext i; simp [r102IsingBias]
  let E := r102BackboneEdges β k u u l
  calc
    r102MeshCov Γ β K k (x,z) =
        expoE (freeLoops 1 Γ β) (r102MeshTilt β 0 K k)
          (fun p => RandomCurrent.sign (r102GridSample β k p i) *
            RandomCurrent.sign (r102GridSample β k p j)) := by
      unfold r102MeshCov
      rw [h]
      congr 1
      funext p
      exact r102_mesh_dyad_on_cell β k p hx hz
    _ = weightedBiasAvg (r102IsingLeft E) (r102IsingRight E) (r102IsingCoupling Γ K E)
        (r102IsingBias β 0 k) (fun σ => RandomCurrent.sign (σ i)*RandomCurrent.sign (σ j)) :=
      r102_actual_ising_normalized hg hb 0 K k hs
        (fun σ => RandomCurrent.sign (σ i)*RandomCurrent.sign (σ j))
    _ = _ := by rw [z0]

end SK
end
end

/- Upstream SKR102BiasedCurrentPassage.lean -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ : ℝ}

theorem r102_mesh_tilt_tame (β h : ℝ) (K : Kern) (k : ℕ) :
    Tame (r102MeshTilt β h K k) :=
  tame_add ⟨r102_mesh_mark_meas β K k,_,r102_mesh_mark_cap β K k⟩
    ⟨r102_mesh_bias_meas β h k,_,r102_mesh_bias_cap β h k⟩

theorem r102_mesh_connected_joint (hg : 0 ≤ Γ) (hb : 0 < β) (h : ℝ) (K : Kern) (k : ℕ) :
    Measurable (r102MeshConnected Γ β h K k) := by
  have := free_prob hg hb 1
  have s : Measurable (fun u => expoE (freeLoops 1 Γ β) (r102MeshTilt β h K k)
      (fun p => r102MeshSpin β k p u)) := by
    unfold expoE
    apply Measurable.div_const
    exact ((((r102_mesh_tilt_meas β h K k).comp measurable_fst).exp.mul
      (r102_mesh_spin_joint β k)).stronglyMeasurable.integral_prod_left).measurable
  have d : Measurable (fun y => expoE (freeLoops 1 Γ β) (r102MeshTilt β h K k)
      (fun p => r102MeshDyad β k p y)) := by
    unfold expoE
    apply Measurable.div_const
    exact ((((r102_mesh_tilt_meas β h K k).comp measurable_fst).exp.mul
      (r102_mesh_dyad_joint β k)).stronglyMeasurable.integral_prod_left).measurable
  exact d.sub ((s.comp measurable_fst).mul (s.comp measurable_snd))

theorem r102_mesh_connected_cap (hg : 0 ≤ Γ) (hb : 0 < β) (h : ℝ) (K : Kern) (k : ℕ)
    (y : ℝ × ℝ) : |r102MeshConnected Γ β h K k y| ≤ 2 := by
  have := free_prob hg hb 1
  have V := r102_mesh_tilt_tame β h K k
  have s (u : ℝ) : |expoE (freeLoops 1 Γ β) (r102MeshTilt β h K k)
      (fun p => r102MeshSpin β k p u)| ≤ 1 :=
    expo_bound V ⟨Measurable.of_uncurry_right (f:=r102MeshSpin β k) (y:=u)
      (r102_mesh_spin_joint β k),1,fun p => (r102_mesh_spin_abs β k p u).le⟩
      (fun p => (r102_mesh_spin_abs β k p u).le)
  have d : |expoE (freeLoops 1 Γ β) (r102MeshTilt β h K k)
      (fun p => r102MeshDyad β k p y)| ≤ 1 :=
    expo_bound V ⟨Measurable.of_uncurry_right (f:=r102MeshDyad (n:=1) β k) (y:=y)
      (r102_mesh_dyad_joint β k),1,fun p => r102_mesh_dyad_cap β k p y⟩
      (fun p => r102_mesh_dyad_cap β k p y)
  have m : |expoE (freeLoops 1 Γ β) (r102MeshTilt β h K k) (fun p => r102MeshSpin β k p y.1) *
      expoE (freeLoops 1 Γ β) (r102MeshTilt β h K k) (fun p => r102MeshSpin β k p y.2)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (s y.2)).trans (s y.1)
  unfold r102MeshConnected
  exact abs_le.mpr ⟨by linarith [(abs_le.mp d).1,(abs_le.mp m).2],
    by linarith [(abs_le.mp d).2,(abs_le.mp m).1]⟩

/-- R102 §6 mixed-current inequality, at the exact ordinary-time
normalization after fixed-circle passage. No finite current inequality
is smuggled into the approximation: it remains the named hypothesis. -/
theorem r102_mixed_current_passage (hg : 0 ≤ Γ) (hb : 0 < β) (h : ℝ) (J L : Kern)
    {x z : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
    {W : (ℝ × ℝ) → ℝ} (hW : Integrable W clock2)
    (finite : ∀ k, r102MeshConnected Γ β h J k (x,z) - r102MeshCov Γ β L k (x,z) ≤
      β^2 * ∫ u, r102MeshCov Γ β L k (x,u.1) * W u *
        r102MeshConnected Γ β h J k (u.2,z) ∂clock2) :
    r102RingConnected Γ β h J (x,z) - r102RingCov Γ β L (x,z) ≤
      β^2 * ∫ u, r102RingCov Γ β L (x,u.1) * W u * r102RingConnected Γ β h J (u.2,z) ∂clock2 := by
  apply le_of_tendsto_of_tendsto
    ((r102_biased_mesh_connected_limit hg hb h J hx hz).sub (r102_mesh_cov_limit hg hb L hx hz)) _
    (Eventually.of_forall finite)
  apply Tendsto.const_mul
  apply tendsto_integral_of_dominated_convergence (fun u => |W u| * 2)
  · intro k
    exact (((r102_mesh_cov_meas hg hb L k).comp
      (measurable_const.prodMk measurable_fst)).aestronglyMeasurable.mul
      hW.aestronglyMeasurable).mul (((r102_mesh_connected_joint hg hb h J k).comp
        (measurable_snd.prodMk measurable_const)).aestronglyMeasurable)
  · exact hW.abs.mul_const 2
  · intro k
    refine Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (r102_mesh_cov_cap hg hb L k (x,u.1))))
      (r102_mesh_connected_cap hg hb h J k (u.2,z)) (abs_nonneg _) (abs_nonneg _)
  · filter_upwards [ae_clock] with u hu
    exact ((r102_mesh_cov_limit hg hb L hx hu.1).mul tendsto_const_nhds).mul
      (r102_biased_mesh_connected_limit hg hb h J hu.2 hz)

end SK
end
end

/- Upstream SKR102CellCurrentSum.lean -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

theorem r102_pos_mark_integrable (J L : Kern) :
    Integrable (fun u => max 0 (J u-L u)) clock2 := by
  have a : Integrable (fun u => J u) clock2 := (Lp.memLp J).integrable (by norm_num)
  have b : Integrable (fun u => L u) clock2 := (Lp.memLp L).integrable (by norm_num)
  exact (integrable_zero _ _ _).sup (a.sub b)

/-- Exactly the two first-exit orientations of each original interaction
label; coefficient is taken after the correctly signed cell integration. -/
def r102CellCurrentSum (J L : Kern) (k : ℕ) (a b : Fin (k+1) → ℝ) : ℝ :=
  ∑ i : Fin (k+1) × Fin (k+1), max 0 (r102GridK J k i-r102GridK L k i) *
      (a i.1*b i.2+a i.2*b i.1)

theorem r102_current_sum_le_both_orientations (J L : Kern) (k : ℕ) (a b : Fin (k+1) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (A B : ℝ → ℝ)
    (hA : ∀ i u, u ∈ r102GridCell k i → A u=a i)
    (hB : ∀ i u, u ∈ r102GridCell k i → B u=b i)
    (hi : Integrable (fun u => max 0 (J u-L u)*(A u.1*B u.2+A u.2*B u.1)) clock2) :
    r102CellCurrentSum J L k a b ≤
      ∫ u, max 0 (J u-L u)*(A u.1*B u.2+A u.2*B u.1) ∂clock2 := by
  rw [r102_grid_cell_pair_sum k hi,r102CellCurrentSum]
  apply Finset.sum_le_sum
  intro i _
  rw [setIntegral_congr_fun (r102_grid_cell_pair_meas k i)
    (g := fun u => max 0 (J u-L u)*(a i.1*b i.2+a i.2*b i.1))
    (fun u hu => by rw [hA _ _ hu.1,hB _ _ hu.2,hA _ _ hu.2,hB _ _ hu.1]),integral_mul_const]
  exact mul_le_mul_of_nonneg_right (r102_grid_positive_increment k i)
    (add_nonneg (mul_nonneg (ha _) (hb _)) (mul_nonneg (ha _) (hb _)))

/-- Symmetric physical mark contrast: two label orientations convert the
half-strength action mark to the single ordinary-time convolution. -/
theorem r102_current_sum_le_twice_single (J L : Kern) (k : ℕ) (a b : Fin (k+1) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (A B : ℝ → ℝ)
    (hA : ∀ i u, u ∈ r102GridCell k i → A u=a i)
    (hB : ∀ i u, u ∈ r102GridCell k i → B u=b i)
    (hsym : ∀ᵐ u ∂clock2, max 0 (J u-L u) = max 0 (J u.swap-L u.swap))
    (hi : Integrable (fun u => max 0 (J u-L u)*(A u.1*B u.2)) clock2) :
    r102CellCurrentSum J L k a b ≤
      2 * ∫ u, A u.1 * max 0 (J u-L u) * B u.2 ∂clock2 := by
  let F : (ℝ × ℝ) → ℝ := fun u => max 0 (J u-L u)*(A u.1*B u.2)
  let G : (ℝ × ℝ) → ℝ := fun u => max 0 (J u-L u)*(A u.2*B u.1)
  have he : G =ᵐ[clock2] fun u => F u.swap := by
    filter_upwards [hsym] with u hu
    change max 0 (J u-L u)*(A u.2*B u.1) = max 0 (J u.swap-L u.swap)*(A u.2*B u.1)
    rw [hu]
  have ig : Integrable G clock2 := (Integrable.swap hi).congr he.symm
  have ib : Integrable (fun u => max 0 (J u-L u)*(A u.1*B u.2+A u.2*B u.1)) clock2 := by
    refine (hi.add ig).congr (Eventually.of_forall fun u => ?_)
    change F u+G u = _
    simp [F,G,mul_add]
  have two := r102_current_sum_le_both_orientations J L k a b ha hb A B hA hB ib
  refine two.trans_eq ?_
  have swap : (∫ u, G u ∂clock2) = ∫ u, F u ∂clock2 :=
    (integral_congr_ae he).trans (integral_prod_swap F)
  have e (u : ℝ × ℝ) : max 0 (J u-L u)*(A u.1*B u.2+A u.2*B u.1)=F u+G u := by
    simp [F,G,mul_add]
  simp_rw [e]
  rw [integral_add hi ig,swap,two_mul]
  congr 1 <;> apply integral_congr_ae <;> exact Eventually.of_forall fun u => by
    simp [F,mul_left_comm,mul_assoc]

end SK
end
end

/- Upstream SKCurrentLabelCount.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
namespace SK.RandomCurrent

variable {E : Type*} [Fintype E] [DecidableEq E]

def redCopies (f : E→ZMod 2) : Finset E := univ.filter (fun e=>f e=1)

def colorOf (S : Finset E) (e : E) : ZMod 2 := if e∈S then 1 else 0

def labeledColorEquiv : (E→ZMod 2) ≃ Finset E where
  toFun := redCopies
  invFun := colorOf
  left_inv f := by
    funext e
    unfold colorOf redCopies
    simp only [mem_filter,mem_univ,true_and]
    generalize h : f e = j
    fin_cases j
    · change (if (0:ZMod 2)=1 then (1:ZMod 2) else 0)=0
      simp
    · change (if (1:ZMod 2)=1 then (1:ZMod 2) else 0)=1
      simp
  right_inv S := by
    ext e
    by_cases h : e∈S <;> simp [redCopies,colorOf,h]

def retainedColorEquiv (k : ℕ) :
    { f : E→ZMod 2 // (redCopies f).card=k } ≃
      { S : Finset E // S.card=k } where
  toFun f := ⟨redCopies f.1,f.2⟩
  invFun S := ⟨colorOf S.1,(congrArg Finset.card (labeledColorEquiv.apply_symm_apply S.1)).trans S.2⟩
  left_inv f := Subtype.ext (labeledColorEquiv.symm_apply_apply f.1)
  right_inv S := Subtype.ext (labeledColorEquiv.apply_symm_apply S.1)

theorem red_color_count (k : ℕ) :
    Nat.card { f : E→ZMod 2 // (redCopies f).card=k } = (Fintype.card E).choose k := by
  rw [Nat.card_congr (retainedColorEquiv (E:=E) k),Nat.card_eq_fintype_card]
  exact Fintype.card_finset_len k

/-- Weight identity for truly distinguishable common copies:
    a fixed subset of the n labeled copies has uniform weight w_J(n).
    Summing over the red fibers reproduces both factorials exactly. -/
theorem labeled_copy_weight (J : ℝ) {n k : ℕ} (hk : k≤n) :
    (Nat.card { f : Fin n→ZMod 2 // (redCopies f).card=k }:ℝ) * edgeWeight J n =
      edgeWeight J k*edgeWeight J (n-k) := by
  rw [red_color_count, Fintype.card_fin]
  have hN : (n.factorial:ℝ)≠0 := by positivity
  have hK : (k.factorial:ℝ)≠0 := by positivity
  have hB : ((n-k).factorial:ℝ)≠0 := by positivity
  have hC : (n.choose k:ℝ)*(k.factorial:ℝ)*((n-k).factorial:ℝ)=(n.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hRatio : (n.choose k:ℝ)/(n.factorial:ℝ)
      =1/((k.factorial:ℝ)*((n-k).factorial:ℝ)) := by
    apply (div_eq_div_iff hN (mul_ne_zero hK hB)).mpr
    simpa only [one_mul,mul_assoc] using hC
  unfold edgeWeight
  rw [show J^n=J^k*J^(n-k) by rw [← pow_add,Nat.add_sub_of_le hk]]
  rw [← mul_div_assoc,mul_comm (n.choose k:ℝ),mul_div_assoc,hRatio]
  field_simp

end SK.RandomCurrent
end
end

/- Upstream SKCurrentReach.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
namespace SK.RandomCurrent

variable {V E : Type*} {s t : E→V} {x y z : V}

noncomputable def CommonWalk.append : {a b c : V} → CommonWalk s t a b → CommonWalk s t b c → CommonWalk s t a c
  | _,_,_, .nil _, w => w
  | _,_,_, .fwd e v, w => .fwd e (CommonWalk.append v w)
  | _,_,_, .rev e v, w => .rev e (CommonWalk.append v w)

theorem reach_edge_same_component (e : E) :
    Nonempty (CommonWalk s t x (s e)) ↔ Nonempty (CommonWalk s t x (t e)) := by
  constructor
  · rintro ⟨p⟩
    exact ⟨p.append (.fwd e (.nil _))⟩
  · rintro ⟨p⟩
    exact ⟨p.append (.rev e (.nil _))⟩

/-- Along the actual active total-current path, some labeled edge
    is the first exit from a common component. An edge of the
    common class cannot be such an exit. -/
theorem first_edge_exit {P : V→Prop} (w : CommonWalk s t x y)
    (hx : P x) (hy : ¬P y) :
    ∃ e : E, (P (s e) ∧ ¬P (t e)) ∨ (P (t e) ∧ ¬P (s e)) := by
  induction w with
  | nil x => exact False.elim (hy hx)
  | fwd e w ih =>
    by_cases h : P (t e)
    · exact ih h hy
    · exact ⟨e,Or.inl ⟨hx,h⟩⟩
  | rev e w ih =>
    by_cases h : P (s e)
    · exact ih h hy
    · exact ⟨e,Or.inr ⟨hx,h⟩⟩

theorem first_excess_edge {P : V→Prop} {Common : E→Prop}
    (hCommon : ∀ e, Common e → (P (s e) ↔ P (t e)))
    (w : CommonWalk s t x y) (hx : P x) (hy : ¬P y) :
    ∃ e : E, ¬Common e ∧ ((P (s e) ∧ ¬P (t e)) ∨ (P (t e) ∧ ¬P (s e))) := by
  obtain ⟨e,he⟩ := first_edge_exit w hx hy
  refine ⟨e,?_ ,he⟩
  intro h
  rcases he with ⟨ha,hb⟩|⟨hb,ha⟩
  · exact hb ((hCommon e h).mp ha)
  · exact ha ((hCommon e h).mpr hb)

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- The parity handshake in a whole active-copy component. Every
    active copy contributes either twice or zero to this component,
    including loops and parallel labeled copies. -/
theorem component_source_zero (s t : E→V) (x : V) :
    (∑ v ∈ univ.filter (fun v=>Nonempty (CommonWalk s t x v)),
      sources s t (1:E→ZMod 2) v) = 0 := by
  classical
  simp only [sources,Pi.one_apply,one_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro e _
  rw [show (∑ v ∈ univ.filter (fun v=>Nonempty (CommonWalk s t x v)),
      pairSource (s e) (t e) v) =
        (if Nonempty (CommonWalk s t x (s e)) then 1 else 0) +
        (if Nonempty (CommonWalk s t x (t e)) then 1 else 0) from by
      simp [pairSource,sum_add_distrib]]
  rw [reach_edge_same_component e,modtwo_cancel]

/-- Any actual two-source active-copy configuration has a connecting
    path. In the mixed-current cancellation this is why the negative
    source term vanishes outside the connected common component. -/
theorem source_pair_connected (s t : E→V) (x y : V)
    (h : sources s t (1:E→ZMod 2)=pairSource x y) :
    Nonempty (CommonWalk s t x y) := by
  classical
  by_contra hn
  have hx : Nonempty (CommonWalk s t x x) := ⟨.nil _⟩
  have hz := component_source_zero s t x
  rw [h] at hz
  have hone : (∑ v ∈ univ.filter (fun v=>Nonempty (CommonWalk s t x v)),
      pairSource x y v) = 1 := by
    simp [pairSource,sum_add_distrib,hx,hn]
  rw [hone] at hz
  exact (by decide : (1:ZMod 2)≠0) hz

end SK.RandomCurrent
end
end

/- Upstream SKMixedCurrentColors.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
namespace SK.RandomCurrent

variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]

def blueColor (f : E→ZMod 2) : E→ZMod 2 := 1+f

theorem both_sources_switch (s t : E→V) {x y : V} (w : CommonWalk s t x y) (f : E→ZMod 2) :
    sources s t (f+pathToggle w)=sources s t f+pairSource x y ∧
    sources s t (blueColor (f+pathToggle w))=sources s t (blueColor f)+pairSource x y := by
  have h : blueColor (f+pathToggle w)=blueColor f+pathToggle w := by simp only [blueColor,add_assoc]
  rw [h,sources_add,sources_add,path_sources]
  exact ⟨rfl,rfl⟩

/-- At fixed common labeled copies and fixed surplus sources C,
    the true red and blue source fibers switch simultaneously. -/
def mixedSwitchFibers (s t : E→V) {x y : V} (w : CommonWalk s t x y) (A B C : V→ZMod 2) :
    {f : E→ZMod 2 // sources s t f=A ∧ sources s t (blueColor f)+C=B} ≃
      {f : E→ZMod 2 // sources s t f=A+pairSource x y ∧
        sources s t (blueColor f)+C=B+pairSource x y} where
  toFun f := ⟨f.1+pathToggle w, by
    obtain ⟨hr,hb⟩ := both_sources_switch s t w f.1
    rw [hr,hb,f.2.1,add_right_comm _ (pairSource x y) C,f.2.2]
    exact ⟨rfl,rfl⟩⟩
  invFun f := ⟨f.1+pathToggle w, by
    obtain ⟨hr,hb⟩ := both_sources_switch s t w f.1
    rw [hr,hb,f.2.1,toggle_twice,add_right_comm _ (pairSource x y) C,f.2.2,toggle_twice]
    exact ⟨rfl,rfl⟩⟩
  left_inv f := Subtype.ext (toggle_twice f.1 (pathToggle w))
  right_inv f := Subtype.ext (toggle_twice f.1 (pathToggle w))

theorem fixed_mixed_color_cancellation (s t : E→V) {x y : V}
    (w : CommonWalk s t x y) (C : V→ZMod 2) :
    Nat.card {f : E→ZMod 2 // sources s t f=0 ∧ sources s t (blueColor f)+C=pairSource x y} =
      Nat.card {f : E→ZMod 2 // sources s t f=pairSource x y ∧ sources s t (blueColor f)+C=0} := by
  have h := Nat.card_congr (mixedSwitchFibers s t w 0 (pairSource x y) C)
  simpa only [zero_add,show pairSource x y+pairSource x y=0 from by
    funext z; exact modtwo_cancel _] using h

end SK.RandomCurrent
end
end

/- Upstream SKMixedCurrentCopyCounts.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
namespace SK.RandomCurrent

variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]

abbrev Copies (n : E→ℕ) := Σ e,Fin (n e)

def redCount {n : E→ℕ} (f : Copies n→ZMod 2) (e : E) : ℕ :=
  (redCopies (fun i : Fin (n e)=>f ⟨e,i⟩)).card

def edgeColorFiber {n : E→ℕ} (k : E→ℕ) :
    {f : Copies n→ZMod 2 // redCount f=k} ≃
      ∀ e : E,{g : Fin (n e)→ZMod 2 // (redCopies g).card=k e} where
  toFun f e := ⟨fun i=>f.1 ⟨e,i⟩,congrFun f.2 e⟩
  invFun z := ⟨fun p=> (z p.1).1 p.2,funext fun e=>(z e).2⟩
  left_inv f := by ext p; rfl
  right_inv z := by funext e; apply Subtype.ext; funext i; rfl

theorem fixed_color_count {n : E→ℕ} (k : E→ℕ) :
    Nat.card {f : Copies n→ZMod 2 // redCount f=k} = ∏ e,(n e).choose (k e) := by
  rw [Nat.card_congr (edgeColorFiber (n:=n) k),Nat.card_eq_fintype_card,Fintype.card_pi]
  apply prod_congr rfl
  intro e _
  have h := red_color_count (E:=Fin (n e)) (k e)
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at h
  exact h

/-- For fixed combined multiplicities, summing the genuinely labeled
    red/blue partitions yields the original product of current weights
    with two distinct factorials per physical edge. -/
theorem fixed_color_weight {n k : E→ℕ} (hk : ∀ e,k e≤n e) (L : E→ℝ) :
    (Nat.card {f : Copies n→ZMod 2 // redCount f=k}:ℝ)*(∏ e,edgeWeight (L e) (n e)) =
      ∏ e,edgeWeight (L e) (k e)*edgeWeight (L e) (n e-k e) := by
  rw [fixed_color_count,Nat.cast_prod,← prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  have h := labeled_copy_weight (L e) (hk e)
  rw [red_color_count,Fintype.card_fin] at h
  exact h

omit [Fintype E] [DecidableEq E] in
theorem blue_red_counts {n : E→ℕ} (f : Copies n→ZMod 2) (e : E) :
    redCount (blueColor f) e = n e-redCount f e := by
  unfold redCount blueColor redCopies
  simp only [Pi.add_apply,Pi.one_apply]
  have hz (a : ZMod 2) : (1+a=1) ↔ a≠1 := by
    have ha := ZMod.val_lt a
    have hb : a.val=0 ∨ a.val=1 := by omega
    rcases hb with h|h
    · have hh : a=0 := ZMod.val_injective 2 (by simpa using h)
      simp [hh]
    · have hh : a=1 := ZMod.val_injective 2 (by rw [ZMod.val_one_eq_one_mod]; exact h)
      simp [hh,modtwo_cancel]
  simp_rw [hz]
  rw [show (univ.filter (fun i : Fin (n e)=>f ⟨e,i⟩≠1)) =
      univ \ univ.filter (fun i : Fin (n e)=>f ⟨e,i⟩=1) from by ext i; simp]
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]

omit [DecidableEq E] in
theorem copy_count_sources (s t : E→V) {n : E→ℕ} (f : Copies n→ZMod 2) :
    sources (s ∘ Sigma.fst : Copies n→V) (t ∘ Sigma.fst) f =
      countSource s t (redCount f) := by
  funext v
  simp only [sources,countSource,Function.comp_apply]
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro e _
  change (∑ i : Fin (n e), f ⟨e,i⟩ * pairSource (s e) (t e) v) = _
  rw [← sum_mul]
  congr 1
  unfold redCount redCopies
  rw [card_eq_sum_ones,Nat.cast_sum,sum_filter]
  apply sum_congr rfl
  intro i _
  change f ⟨e,i⟩ = (if f ⟨e,i⟩=1 then (1:ℕ) else 0 : ZMod 2)
  generalize f ⟨e,i⟩ = a
  fin_cases a
  · change (0:ZMod 2)=(if (0:ZMod 2)=1 then (1:ℕ) else 0 : ZMod 2)
    simp
  · change (1:ZMod 2)=(if (1:ZMod 2)=1 then (1:ℕ) else 0 : ZMod 2)
    simp

end SK.RandomCurrent
end
end

/- Upstream SKMixedCurrentReindex.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
open scoped ENNReal
namespace SK.RandomCurrent

variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]

def CountBelow (n : E→ℕ) := {k : E→ℕ // ∀ e,k e≤n e}

omit [Fintype E] [DecidableEq E] in
private theorem below_heq {n m : E→ℕ} (h : n=m) (x : CountBelow n) (y : CountBelow m)
    (hx : x.1=y.1) : HEq x y := by
  subst m
  exact heq_of_eq (Subtype.ext hx)

def countPairEquiv : ((E→ℕ)×(E→ℕ)) ≃ (Σ n : E→ℕ,CountBelow n) where
  toFun u := ⟨u.1+u.2,⟨u.1,fun e=>Nat.le_add_right (u.1 e) (u.2 e)⟩⟩
  invFun u := (u.2.1,u.1-u.2.1)
  left_inv u := by
    apply Prod.ext
    · rfl
    · funext e
      change u.1 e+u.2 e-u.1 e=u.2 e
      omega
  right_inv u := by
    have h : u.2.1+(u.1-u.2.1)=u.1 := by
      funext e
      exact Nat.add_sub_of_le (u.2.2 e)
    exact Sigma.ext h (below_heq h _ _ rfl)

omit [DecidableEq E] in
theorem countSource_add (s t : E→V) (m n : E→ℕ) :
    countSource s t (m+n)=countSource s t m+countSource s t n := by
  unfold countSource
  simp only [Pi.add_apply,Nat.cast_add]
  exact sources_add _ _ _ _

def countWeight (L : E→ℝ) (n : E→ℕ) : ℝ≥0∞ :=
  ∏ e,ENNReal.ofReal (edgeWeight (L e) (n e))

omit [DecidableEq E] in
theorem edgeWeights_nonneg {L : E→ℝ} (hL : ∀ e,0≤L e) (n : E→ℕ) :
    0≤∏ e,edgeWeight (L e) (n e) :=
  prod_nonneg (fun e _=>edgeWeight_nonneg (hL e) (n e))

omit [DecidableEq E] in
theorem countWeight_eq_real {L : E→ℝ} (hL : ∀ e,0≤L e) (n : E→ℕ) :
    countWeight L n=ENNReal.ofReal (∏ e,edgeWeight (L e) (n e)) :=
  (ENNReal.ofReal_prod_of_nonneg (fun e _=>edgeWeight_nonneg (hL e) _)).symm

omit [DecidableEq E] in
/-- There is no cutoff: splitting each upper-law edge intensity into a
    common intensity and a surplus yields a product law on all counts. -/
theorem countWeight_split {L D : E→ℝ} (hL : ∀ e,0≤L e) (hD : ∀ e,0≤D e)
    (n : E→ℕ) :
    countWeight (L+D) n = ∏ e,∑ k∈range (n e+1),
      ENNReal.ofReal (edgeWeight (L e) k)*ENNReal.ofReal (edgeWeight (D e) (n e-k)) := by
  unfold countWeight
  apply prod_congr rfl
  intro e _
  have hn : ∀ k ∈ range (n e+1),
      0≤edgeWeight (L e) k*edgeWeight (D e) (n e-k) :=
    fun k _=>mul_nonneg (edgeWeight_nonneg (hL e) _) (edgeWeight_nonneg (hD e) _)
  simp_rw [← ENNReal.ofReal_mul (edgeWeight_nonneg (hL e) _)]
  rw [← ENNReal.ofReal_sum_of_nonneg hn]
  congr 1
  exact split_weight (L e) (D e) (n e)

omit [Fintype E] [DecidableEq E] in
theorem redCount_le {n : E→ℕ} (f : Copies n→ZMod 2) (e : E) : redCount f e≤n e := by
  unfold redCount redCopies
  exact (card_filter_le _ _).trans (by rw [card_univ,Fintype.card_fin])

theorem fiber_weight_ofReal {n k : E→ℕ} (hk : ∀ e,k e≤n e)
    {L : E→ℝ} (hL : ∀ e,0≤L e) :
    (Nat.card {f : Copies n→ZMod 2 // redCount f=k}:ℝ≥0∞) * countWeight L n =
      countWeight L k * countWeight L (n-k) := by
  rw [countWeight_eq_real hL n,countWeight_eq_real hL k,countWeight_eq_real hL (n-k),
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (edgeWeights_nonneg hL _),fixed_color_weight hk L,
    ← prod_mul_distrib]
  rfl

end SK.RandomCurrent
end
end

/- Upstream SKMixedCurrentSectors.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
open scoped ENNReal
namespace SK.RandomCurrent

variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]

abbrev CopyS (s : E→V) (n : E→ℕ) : Copies n→V := s ∘ Sigma.fst

def colorMass (s t : E→V) (L : E→ℝ) (n : E→ℕ)
    (A B C : V→ZMod 2) : ℝ≥0∞ :=
  (Nat.card {f : Copies n→ZMod 2 // sources (CopyS s n) (CopyS t n) f=A ∧
    sources (CopyS s n) (CopyS t n) (blueColor f)+C=B}:ℝ≥0∞) * countWeight L n

theorem tsum_const_natCard {T : Type*} [Finite T] (a : ℝ≥0∞) :
    (∑' _ : T,a)=(Nat.card T:ℝ≥0∞)*a := by
  let _ := Fintype.ofFinite T
  rw [tsum_fintype,sum_const,nsmul_eq_mul,card_univ,Nat.card_eq_fintype_card]

omit [DecidableEq E] in
theorem copy_sector_iff (s t : E→V) {n : E→ℕ} (f : Copies n→ZMod 2)
    (A B C : V→ZMod 2) :
    (sources (CopyS s n) (CopyS t n) f=A ∧
      sources (CopyS s n) (CopyS t n) (blueColor f)+C=B) ↔
      (countSource s t (redCount f)=A ∧ countSource s t (n-redCount f)+C=B) := by
  have hR := copy_count_sources s t f
  have hB := copy_count_sources s t (blueColor f)
  rw [CopyS,CopyS,hR,hB,show redCount (blueColor f)=n-redCount f from
    funext fun e=>blue_red_counts f e]

/-- Exact combined-copy sum, retaining the actual charge C supplied
    by surplus copies of the upper law. This is valid simultaneously
    for two endpoint sectors and all fixed count vectors. -/
theorem colorMass_reindexed (s t : E→V) {L : E→ℝ} (hL : ∀ e,0≤L e)
    (n : E→ℕ) (A B C : V→ZMod 2) :
    colorMass s t L n A B C =
      ∑' k : CountBelow n,
        if countSource s t k.1=A ∧ countSource s t (n-k.1)+C=B then
          countWeight L k.1 * countWeight L (n-k.1) else 0 := by
  classical
  let P : (Copies n→ZMod 2)→Prop := fun f=>
    sources (CopyS s n) (CopyS t n) f=A ∧ sources (CopyS s n) (CopyS t n) (blueColor f)+C=B
  let g : (Copies n→ZMod 2)→CountBelow n := fun f=>⟨redCount f,redCount_le f⟩
  let W := countWeight L n
  have hl : colorMass s t L n A B C=(∑' f : {f // P f},W) := by
    rw [tsum_const_natCard]
    rfl
  rw [hl,← ENNReal.tsum_fiberwise (fun _ : {f // P f}=>W) (fun f=>g f.1)]
  apply tsum_congr
  intro k
  have hiff (f : Copies n→ZMod 2) (hr : redCount f=k.1) :
      P f ↔ (countSource s t k.1=A ∧ countSource s t (n-k.1)+C=B) := by
    rw [show P f ↔ (countSource s t (redCount f)=A ∧ countSource s t (n-redCount f)+C=B)
      from copy_sector_iff s t f A B C,hr]
  by_cases h : countSource s t k.1=A ∧ countSource s t (n-k.1)+C=B
  · rw [if_pos h,tsum_const_natCard]
    let equiv : {f : {f // P f} // g f.1=k} ≃ {f : Copies n→ZMod 2 // redCount f=k.1} :=
      { toFun := fun f => ⟨f.1.1,congrArg Subtype.val f.2⟩
        invFun := fun f => ⟨⟨f.1,(hiff _ f.2).2 h⟩,Subtype.ext f.2⟩
        left_inv := fun f => Subtype.ext (Subtype.ext rfl)
        right_inv := fun f => Subtype.ext rfl }
    change (Nat.card {f : {f // P f} // g f.1=k}:ℝ≥0∞) * W = _
    rw [Nat.card_congr equiv]
    exact fiber_weight_ofReal k.2 hL
  · rw [if_neg h]
    have hi (f : {f : {f // P f} // g f.1=k}) : False :=
      h ((hiff _ (congrArg Subtype.val f.2)).1 f.1.2)
    exact ENNReal.tsum_eq_zero.2 (fun f=>False.elim (hi f))

variable [Fintype V]

/-- True two-current product at equal couplings, split over every
    possible combined edge multiplicity, with no source replacement. -/
theorem sameLaw_source_product (s t : E→V) {L : E→ℝ} (hL : ∀ e,0≤L e)
    (A B : V→ZMod 2) :
    currentPartition s t L A * currentPartition s t L B =
      ∑' n : E→ℕ,colorMass s t L n A B 0 := by
  change (∑' k : E→ℕ, if countSource s t k=A then countWeight L k else 0) *
      (∑' q : E→ℕ, if countSource s t q=B then countWeight L q else 0) = _
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  let W : ((E→ℕ)×(E→ℕ))→ℝ≥0∞ := fun z =>
    (if countSource s t z.1=A then countWeight L z.1 else 0) *
      (if countSource s t z.2=B then countWeight L z.2 else 0)
  change (∑' i,∑' j,W (i,j)) = _
  rw [← ENNReal.tsum_prod' (f:=W)]
  rw [← Equiv.tsum_eq (countPairEquiv (E:=E)).symm W,
    ENNReal.tsum_sigma' (fun z=>W (countPairEquiv.symm z))]
  apply tsum_congr
  intro n
  rw [colorMass_reindexed s t hL]
  apply tsum_congr
  intro k
  change (if countSource s t k.1=A then countWeight L k.1 else 0) *
    (if countSource s t (n-k.1)=B then countWeight L (n-k.1) else 0) = _
  by_cases hA : countSource s t k.1=A <;> by_cases hB : countSource s t (n-k.1)=B <;>
    simp [hA,hB]

end SK.RandomCurrent
end
end

/- Upstream SKMixedCurrentFirstExcess.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
namespace SK.RandomCurrent

variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]

noncomputable def CommonWalk.includeEdges {s t : E→V} {G : E→Prop} :
    {x y : V} → CommonWalk (s ∘ Subtype.val : {e // G e}→V)
      (t ∘ Subtype.val) x y → CommonWalk s t x y
  | _,_, .nil x => .nil x
  | _,_, .fwd e w => .fwd e.1 (CommonWalk.includeEdges w)
  | _,_, .rev e w => .rev e.1 (CommonWalk.includeEdges w)

omit [DecidableEq E] in
theorem red_source_active (s t : E→V) (f : E→ZMod 2) :
    sources (s ∘ Subtype.val : {e // f e=1}→V) (t ∘ Subtype.val) 1=sources s t f := by
  funext v
  simp only [sources,Pi.one_apply,one_mul,Function.comp_apply]
  rw [← Finset.subtype_univ (fun e=>f e=1),
    Finset.sum_subtype_eq_sum_filter (s:=univ) (p:=fun e=>f e=1)
      (fun e=>pairSource (s e) (t e) v),sum_filter]
  apply sum_congr rfl
  intro e _
  have hz : (f e).val=0 ∨ (f e).val=1 := by
    have hh := ZMod.val_lt (f e)
    omega
  rcases hz with h|h
  · have h' : f e=0 := ZMod.val_injective 2 (by simpa using h)
    simp [h']
  · have h' : f e=1 := ZMod.val_injective 2 (by rw [ZMod.val_one_eq_one_mod]; exact h)
    simp [h']

omit [DecidableEq E] in
/-- If the lower-law red current has x,y sources, both belong to
    a single common component. This is why the negative source
    term has no mass in the exterior first-excess remainder. -/
theorem red_source_connects [Fintype V] (s t : E→V) (f : E→ZMod 2) {x y : V}
    (h : sources s t f=pairSource x y) : Nonempty (CommonWalk s t x y) := by
  have h' := (red_source_active s t f).trans h
  obtain ⟨w⟩ := source_pair_connected (s ∘ Subtype.val : {e // f e=1}→V)
    (t ∘ Subtype.val) x y h'
  exact ⟨w.includeEdges⟩

omit [DecidableEq E] in
theorem disconnected_negative_empty [Fintype V] (s t : E→V) {x y : V}
    (h : ¬Nonempty (CommonWalk s t x y)) (C : V→ZMod 2) :
    IsEmpty {f : E→ZMod 2 // sources s t f=pairSource x y ∧
      sources s t (blueColor f)+C=0} :=
  ⟨fun f=>h (red_source_connects s t f.1 f.2.1)⟩

private theorem pair_splice (x u v y : V) :
    pairSource x y+pairSource x u+pairSource u v=pairSource v y := by
  rw [pair_swap x y,pair_concat,pair_concat,pair_swap]

/-- Exact first-excess charge switch after deleting one surplus
    copy with endpoints u,v, using a common path from x to u. -/
def excessPeelFiber (s t : E→V) {x u v y : V} (w : CommonWalk s t x u) (C : V→ZMod 2) :
    {f : E→ZMod 2 // sources s t f=0 ∧ sources s t (blueColor f)+C=pairSource x y} ≃
    {f : E→ZMod 2 // sources s t f=pairSource x u ∧
      sources s t (blueColor f)+(C+pairSource u v)=pairSource v y} where
  toFun f := ⟨f.1+pathToggle w,by
    obtain ⟨hR,hB⟩ := both_sources_switch s t w f.1
    refine ⟨by rw [hR,f.2.1,zero_add],?_⟩
    rw [hB]
    calc
      _ = (sources s t (blueColor f)+C)+pairSource x u+pairSource u v := by abel
      _ = _ := by rw [f.2.2,pair_splice]⟩
  invFun f := ⟨f.1+pathToggle w,by
    obtain ⟨hR,hB⟩ := both_sources_switch s t w f.1
    have hX : pairSource x u+pairSource x u=0 := by
      funext z
      exact modtwo_cancel _
    have hV : pairSource u v+pairSource u v=0 := by
      funext z
      exact modtwo_cancel _
    refine ⟨by rw [hR,f.2.1,hX],?_⟩
    rw [hB]
    calc
      _ = (sources s t (blueColor f)+pairSource x u+C)+(pairSource u v+pairSource u v) := by
        rw [hV,add_zero]
      _ = (sources s t (blueColor f)+(C+pairSource u v))+pairSource x u+pairSource u v := by abel
      _ = pairSource x y+(pairSource x u+pairSource x u)+(pairSource u v+pairSource u v) := by
        rw [f.2.2,← pair_splice x u v y]
        abel
      _ = _ := by rw [hX,hV,add_zero,add_zero]⟩
  left_inv f := Subtype.ext (toggle_twice f.1 (pathToggle w))
  right_inv f := Subtype.ext (toggle_twice f.1 (pathToggle w))

/-- Conditional one-label transport bound with its literal factorial
    weight. It is valid before summing more current configurations. -/
theorem excess_peel_weighted (s t : E→V) {x u v y : V} (w : CommonWalk s t x u)
    (C : V→ZMod 2) {J : ℝ} (hJ : 0≤J) (n : ℕ) :
    edgeWeight J (n+1) *
        (Nat.card {f : E→ZMod 2 // sources s t f=0 ∧ sources s t (blueColor f)+C=pairSource x y}:ℝ) ≤
      J*edgeWeight J n *
        (Nat.card {f : E→ZMod 2 // sources s t f=pairSource x u ∧
          sources s t (blueColor f)+(C+pairSource u v)=pairSource v y}:ℝ) := by
  rw [Nat.card_congr (excessPeelFiber s t w C)]
  exact mul_le_mul_of_nonneg_right (peel_bound hJ n) (Nat.cast_nonneg _)

end SK.RandomCurrent
end
end

/- Upstream SKCurrentGhostSwitch.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
namespace SK.RandomCurrent

variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]

abbrev ColorSector (s t : E→V) (A B : V→ZMod 2) :=
  {f : E→ZMod 2 // sources s t f=A ∧ sources s t (blueColor f)=B}

omit [DecidableEq E] in
theorem translate_colors (s t : E→V) (u f : E→ZMod 2) :
    sources s t (f+u)=sources s t f+sources s t u ∧
      sources s t (blueColor (f+u))=sources s t (blueColor f)+sources s t u := by
  have h : blueColor (f+u)=blueColor f+u := by simp only [blueColor,add_assoc]
  rw [h,sources_add,sources_add]
  exact ⟨rfl,rfl⟩

omit [DecidableEq E] in
/-- GKS at fixed true distinguishable multiplicities; when the signed
    sector exists, translate by one witness. Otherwise its mass vanishes. -/
theorem fixed_GKS (s t : E→V) (A B : V→ZMod 2) :
    Nat.card (ColorSector s t A B) ≤ Nat.card (ColorSector s t 0 (A+B)) := by
  by_cases h : Nonempty (ColorSector s t A B)
  · obtain ⟨w⟩ := h
    have hA : A+A=0 := by
      funext z
      exact modtwo_cancel _
    let e : ColorSector s t A B ≃ ColorSector s t 0 (A+B) :=
      { toFun := fun f=>⟨f.1+w.1,by
          obtain ⟨hR,hB⟩ := translate_colors s t w.1 f.1
          rw [hR,hB,f.2.1,f.2.2,w.2.1,hA,add_comm B A]
          exact ⟨rfl,rfl⟩⟩
        invFun := fun f=>⟨f.1+w.1,by
          obtain ⟨hR,hB⟩ := translate_colors s t w.1 f.1
          rw [hR,hB,f.2.1,f.2.2,w.2.1,zero_add,add_right_comm A B A,hA,zero_add]
          exact ⟨rfl,rfl⟩⟩
        left_inv := fun f=>Subtype.ext (toggle_twice f.1 w.1)
        right_inv := fun f=>Subtype.ext (toggle_twice f.1 w.1) }
    exact (Nat.card_congr e).le
  · let _ : IsEmpty (ColorSector s t A B) := not_nonempty_iff.mp h
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

/-- Literal ghost switch: at fixed common copy multiplicities the
    split source sectors xg and yg are exactly the xy/empty sector when
    y belongs to the ghost component. If no ghost path exists, the
    split sector has zero mass. This does not assume a field shape. -/
theorem fixed_ghost_switch [Fintype V] (s t : E→V) (x y g : V) :
    Nat.card (ColorSector s t (pairSource x g) (pairSource y g)) =
      if Nonempty (CommonWalk s t y g) then Nat.card (ColorSector s t (pairSource x y) 0) else 0 := by
  split
  next h =>
    obtain ⟨w⟩ := h
    symm
    have hs := Nat.card_congr (mixedSwitchFibers s t w (pairSource x y) 0 0)
    simpa only [ColorSector,add_zero,zero_add,pair_concat] using hs
  next h =>
    let _ : IsEmpty (ColorSector s t (pairSource x g) (pairSource y g)) :=
      ⟨fun f=>h (red_source_connects s t (blueColor f.1) f.2.2)⟩
    exact Nat.card_of_isEmpty

end SK.RandomCurrent
end
end

/- Upstream SKCurrentActualGKS.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
open scoped ENNReal
namespace SK.RandomCurrent

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem currentPartition_ne_top (s t : E→V) {L : E→ℝ} (hL : ∀ e,0≤L e)
    (A : V→ZMod 2) : currentPartition s t L A≠⊤ := by
  rw [factorial_current_partition s t hL]
  refine ENNReal.sum_ne_top.2 (fun I _=>?_ )
  split <;> simp

theorem empty_current_toReal_pos (s t : E→V) {L : E→ℝ} (hL : ∀ e,0≤L e) :
    0<(currentPartition s t L 0).toReal := by
  have h : 0 < isingSpinSum s t L 0 := by
    unfold isingSpinSum
    simp only [character_zero,one_mul]
    exact sum_pos (fun f _=>Real.exp_pos _) univ_nonempty
  rw [isingSpinSum_eq_current s t hL] at h
  exact pos_of_mul_pos_right h (by positivity)

theorem actual_current_GKS (s t : E→V) {L : E→ℝ} (hL : ∀ e,0≤L e)
    (A B : V→ZMod 2) :
    currentPartition s t L A * currentPartition s t L B ≤
      currentPartition s t L 0 * currentPartition s t L (A+B) := by
  rw [sameLaw_source_product s t hL,sameLaw_source_product s t hL]
  apply ENNReal.tsum_le_tsum
  intro n
  unfold colorMass
  simp only [add_zero]
  gcongr
  exact fixed_GKS (CopyS s n) (CopyS t n) A B

/-- Exact ordinary zero-field monomial GKS inequality in the
    normalized original finite Ising measure. -/
theorem actual_normalized_GKS (s t : E→V) {L : E→ℝ} (hL : ∀ e,0≤L e)
    (A B : V→ZMod 2) :
    currentMoment s t L A * currentMoment s t L B ≤ currentMoment s t L (A+B) := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (currentPartition_ne_top s t hL 0)
    (currentPartition_ne_top s t hL (A+B))) (actual_current_GKS s t hL A B)
  simp only [ENNReal.toReal_mul] at h
  unfold currentMoment
  rw [div_mul_div_comm]
  have hp := empty_current_toReal_pos s t hL
  have hb := (mul_pos hp hp)
  apply (div_le_iff₀ hb).2
  calc
    _ ≤ (currentPartition s t L 0).toReal * (currentPartition s t L (A+B)).toReal := h
    _ = _ := by field_simp

/-- GKS-I for every genuine parity-weighted monomial. -/
theorem actual_normalized_monomial_nonneg (s t : E→V) {L : E→ℝ}
    (hL : ∀ e,0≤L e) (A : V→ZMod 2) :
    0 ≤ isingSpinSum s t L A / isingSpinSum s t L 0 := by
  rw [normalized_spin_eq_current s t hL]
  unfold currentMoment
  positivity

end SK.RandomCurrent
end
end

/- Upstream SKR102ActualMixedCurrent.lean -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK
open RandomCurrent

def r102FiniteG (Γ : ℝ) (L : Kern) {k : ℕ} (E : R102Backbone k) (a b : Fin (k+1)) : ℝ :=
  weightedBiasAvg (r102IsingLeft E) (r102IsingRight E) (r102IsingCoupling Γ L E)
    (fun _ => 0) (fun σ => RandomCurrent.sign (σ a)*RandomCurrent.sign (σ b))

def r102FiniteR (Γ β h : ℝ) (J : Kern) {k : ℕ} (E : R102Backbone k) (a b : Fin (k+1)) : ℝ :=
  biasedConnected (r102IsingLeft E) (r102IsingRight E) (r102IsingCoupling Γ J E)
    (r102IsingBias β h k) a b

/-- The exact label set of the finite comparator. No weakened or relabeled
model statement: common backbone excess is identically zero, but every
physical interaction label is retained, with both first-exit orientations. -/
def R102FiniteComparator (Γ β h : ℝ) (J L : Kern) : Prop :=
  ∀ k u l, (r102GridPinSet k).sort (· ≤ ·) = u::l →
    let E := r102BackboneEdges β k u u l
    let G := r102FiniteG Γ L E
    let R := r102FiniteR Γ β h J E
    (∀ a b, 0 ≤ G a b) ∧ (∀ a b, 0 ≤ R a b) ∧
      ∀ x z, R x z-G x z ≤ ∑ e : R102BondLabels E,
        max 0 (r102IsingCoupling Γ J E e-r102IsingCoupling Γ L E e) *
          (G x (r102IsingLeft E e)*R (r102IsingRight E e) z +
          G x (r102IsingRight E e)*R (r102IsingLeft E e) z)

theorem r102_label_excess_eq (Γ : ℝ) (J L : Kern) {k : ℕ} (E : R102Backbone k)
    (a b : Fin (k+1) → ℝ) :
    (∑ e : R102BondLabels E,
      max 0 (r102IsingCoupling Γ J E e-r102IsingCoupling Γ L E e) *
        (a (r102IsingLeft E e)*b (r102IsingRight E e) +
         a (r102IsingRight E e)*b (r102IsingLeft E e))) = r102CellCurrentSum J L k a b := by
  simp only [Fintype.sum_sum_type,r102IsingCoupling,r102IsingLeft,r102IsingRight,
    Sum.elim_inl,Sum.elim_inr,sub_self,max_self,zero_mul,Finset.sum_const_zero,zero_add,
    r102CellCurrentSum]

variable {Γ β : ℝ}

theorem r102_mesh_mixed_integrable (hg : 0 ≤ Γ) (hb : 0 < β) (h : ℝ) (J L : Kern) (k : ℕ)
    (x z : ℝ) :
    Integrable (fun u => max 0 (J u-L u) *
      (r102MeshCov Γ β L k (x,u.1)*r102MeshConnected Γ β h J k (u.2,z))) clock2 := by
  have hi := r102_pos_mark_integrable J L
  have ma : Measurable (fun u : ℝ × ℝ => r102MeshCov Γ β L k (x,u.1)) :=
    (r102_mesh_cov_meas hg hb L k).comp (measurable_const.prodMk measurable_fst)
  have mb : Measurable (fun u : ℝ × ℝ => r102MeshConnected Γ β h J k (u.2,z)) :=
    (r102_mesh_connected_joint hg hb h J k).comp (measurable_snd.prodMk measurable_const)
  apply (hi.abs.mul_const 2).mono' (hi.aestronglyMeasurable.mul (ma.mul mb).aestronglyMeasurable)
  refine Eventually.of_forall fun u => ?_
  change ‖max 0 (J u-L u) * (r102MeshCov Γ β L k (x,u.1) *
    r102MeshConnected Γ β h J k (u.2,z))‖ ≤ |max 0 (J u-L u)| * 2
  rw [Real.norm_eq_abs,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (abs_nonneg _) (r102_mesh_cov_cap hg hb L k (x,u.1))).trans
      (r102_mesh_connected_cap hg hb h J k (u.2,z))) (abs_nonneg _)

theorem r102_mesh_mixed_bound_from_finite (hg : 0 < Γ) (hb : 0 < β) (h : ℝ) (J L : Kern)
    (hC : R102FiniteComparator Γ β h J L)
    (hsym : ∀ᵐ u ∂clock2, max 0 (J u-L u) = max 0 (J u.swap-L u.swap))
    {x z : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (hz : z ∈ Ioc (0:ℝ) 1) (k : ℕ) :
    r102MeshConnected Γ β h J k (x,z) - r102MeshCov Γ β L k (x,z) ≤
      2*∫ u, r102MeshCov Γ β L k (x,u.1)*max 0 (J u-L u)*
        r102MeshConnected Γ β h J k (u.2,z) ∂clock2 := by
  obtain ⟨u,l,hs⟩ := r102_sorted_grid_nonempty k
  obtain ⟨i,hi⟩ := r102_grid_cell_exists k hx
  obtain ⟨j,hj⟩ := r102_grid_cell_exists k hz
  obtain ⟨pG,pR,bound⟩ := hC k u l hs
  let E := r102BackboneEdges β k u u l
  let A : ℝ → ℝ := fun v => r102MeshCov Γ β L k (x,v)
  let B : ℝ → ℝ := fun v => r102MeshConnected Γ β h J k (v,z)
  let a : Fin (k+1) → ℝ := r102FiniteG Γ L E i
  let b : Fin (k+1) → ℝ := fun t => r102FiniteR Γ β h J E t j
  have g {i' : Fin (k+1)} {v : ℝ} (hv : v ∈ r102GridCell k i') : A v=a i' :=
    r102_actual_ising_zero_bias hg hb L k hs hi hv
  have r {j' : Fin (k+1)} {v : ℝ} (hv : v ∈ r102GridCell k j') : B v=b j' :=
    r102_actual_ising_connected hg hb h J k hs hv hj
  calc
    _ = r102FiniteR Γ β h J E i j-r102FiniteG Γ L E i j := congrArg₂ (·-·) (r hi) (g hj)
    _ ≤ r102CellCurrentSum J L k a b := (bound i j).trans_eq (r102_label_excess_eq Γ J L E a b)
    _ ≤ _ := r102_current_sum_le_twice_single J L k a b (fun t => pG i t) (fun t => pR t j)
      A B (fun _ _ m => g m) (fun _ _ m => r m) hsym (r102_mesh_mixed_integrable hg.le hb h J L k x z)

/-- The entire actual quantum fixed-circle comparison reduces to one
finite labeled spin inequality; no auxiliary mesh convergence or rate
is assumed. The outer factor 2 here is on the ACTION mark (half the
ordinary-time interaction after β² scaling). -/
theorem r102_actual_mixed_from_finite (hg : 0 < Γ) (hb : 0 < β) (h : ℝ) (J L : Kern)
    (hC : R102FiniteComparator Γ β h J L)
    (hsym : ∀ᵐ u ∂clock2, max 0 (J u-L u) = max 0 (J u.swap-L u.swap))
    {x z : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (hz : z ∈ Ioc (0:ℝ) 1) :
    r102RingConnected Γ β h J (x,z)-r102RingCov Γ β L (x,z) ≤
      2*∫ u, r102RingCov Γ β L (x,u.1)*max 0 (J u-L u)*
        r102RingConnected Γ β h J (u.2,z) ∂clock2 := by
  let c : ℝ := 2/β^2
  let W : (ℝ × ℝ) → ℝ := fun u => c * max 0 (J u-L u)
  have hW : Integrable W clock2 := (r102_pos_mark_integrable J L).const_mul c
  have scale_eq (A B : ℝ × ℝ → ℝ) :
      β^2*(∫ u, A u * W u * B u ∂clock2) =
        2*∫ u, A u * max 0 (J u-L u) * B u ∂clock2 := by
    have e (u : ℝ × ℝ) : A u * W u * B u = c*(A u * max 0 (J u-L u) * B u) := by
      simp only [W]; ring
    simp_rw [e]
    rw [integral_const_mul,← mul_assoc,show β^2*c=2 by unfold c; field_simp]
  have f := r102_mixed_current_passage hg.le hb h J L
    (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self hz) hW
    (fun k => (r102_mesh_mixed_bound_from_finite hg hb h J L hC hsym hx hz k).trans_eq
      (scale_eq _ _).symm)
  rw [scale_eq] at f
  exact f

theorem r102_finite_G_nonnegative (hg : 0 < Γ) {L : Kern}
    (hL : ∀ᵐ u ∂clock2, 0 ≤ L u) {k : ℕ} (E : R102Backbone k)
    (hE : ∀ e ∈ E, 0 < e.2) (i j : Fin (k+1)) :
    0 ≤ r102FiniteG Γ L E i j := by
  unfold r102FiniteG
  rw [biased_bond_eq_ghost_current (r102IsingLeft E) (r102IsingRight E)
    (r102_actual_ising_coupling_nonneg hg hL E hE) (fun _ => le_rfl) i j]
  unfold currentMoment
  positivity

theorem r102_finite_R_nonnegative (hg : 0 < Γ) (hb : 0 ≤ β) {h : ℝ} (hh : 0 ≤ h) {J : Kern}
    (hJ : ∀ᵐ u ∂clock2, 0 ≤ J u) {k : ℕ} (E : R102Backbone k)
    (hE : ∀ e ∈ E, 0 < e.2) (i j : Fin (k+1)) :
    0 ≤ r102FiniteR Γ β h J E i j := by
  let s := r102IsingLeft E
  let t := r102IsingRight E
  let Js := r102IsingCoupling Γ J E
  let H := r102IsingBias β h k
  have a := r102_actual_ising_coupling_nonneg hg hJ E hE
  have b := r102_actual_ising_bias_nonneg hb hh k
  unfold r102FiniteR
  rw [biased_connected_ghost_current s t a b]
  have nn (e : R102BondLabels E ⊕ Fin (k+1)) : 0 ≤ ghostCoupling Js H e := by
    cases e with
    | inl e => exact a e
    | inr e => exact b e
  have gs := actual_normalized_GKS (ghostL s) (ghostR t) nn
      (pairSource none (some i)) (pairSource none (some j))
  rw [pair_swap none (some i),pair_concat] at gs
  rw [pair_swap (some i) none] at gs
  exact sub_nonneg.mpr gs

/-- Positivity is automatic for genuine nonnegative marked bonds and
nonnegative h, by exact finite GKS and the normalized ghost identity. Thus
the labeled excess-side inequality is the only remaining finite input. -/
theorem r102_comparator_of_graph_bound (hg : 0 < Γ) (hb : 0 < β) {h : ℝ} (hh : 0 ≤ h) {J L : Kern}
    (hJ : ∀ᵐ u ∂clock2, 0 ≤ J u) (hL : ∀ᵐ u ∂clock2, 0 ≤ L u)
    (bound : ∀ k u l, (r102GridPinSet k).sort (· ≤ ·) = u::l →
      let E := r102BackboneEdges β k u u l
      let G := r102FiniteG Γ L E
      let R := r102FiniteR Γ β h J E
      ∀ x z, R x z-G x z ≤ ∑ e : R102BondLabels E,
        max 0 (r102IsingCoupling Γ J E e-r102IsingCoupling Γ L E e) *
          (G x (r102IsingLeft E e)*R (r102IsingRight E e) z +
           G x (r102IsingRight E e)*R (r102IsingLeft E e) z)) :
    R102FiniteComparator Γ β h J L := by
  intro k u l hs
  have hu : u ∈ r102GridPinSet k := r102_sort_grid_mem k (by rw [hs]; exact List.mem_cons_self)
  have hl : ∀ b ∈ l, b ∈ r102GridPinSet k := fun b hm => r102_sort_grid_mem k
    (by rw [hs]; exact List.mem_cons_of_mem u hm)
  have ho : (u::l).Pairwise (· < ·) := by rw [← hs]; exact r102_sorted_grid_strict k
  have hp := r102_backbone_duration_pos hb k hu hu hl ho
  exact ⟨r102_finite_G_nonnegative hg hL _ hp,r102_finite_R_nonnegative hg hb.le hh hJ _ hp,bound k u l hs⟩

def r102OrdinaryMark (β : ℝ) (J : Kern) : Kern := (β^2/2) • J

theorem r102_ordinary_positive_part (β : ℝ) (J L : Kern) :
    (fun u => max 0 (r102OrdinaryMark β J u-r102OrdinaryMark β L u)) =ᵐ[clock2]
      (fun u => (β^2/2) * max 0 (J u-L u)) := by
  filter_upwards [Lp.coeFn_smul (β^2/2) J,Lp.coeFn_smul (β^2/2) L] with u a b
  change r102OrdinaryMark β J u = (β^2/2)*J u at a
  change r102OrdinaryMark β L u = (β^2/2)*L u at b
  rw [a,b,← mul_sub,mul_max_of_nonneg 0 _ (by positivity : 0 ≤ β^2/2),mul_zero]

/-- Ordinary-time mixed-current comparison for the original one-site
ring with physical kernels J,L. Both ordered integration variables give
β² and the half-strength action mark cancels the two label orientations. -/
theorem r102_ordinary_mixed_from_finite (hg : 0 < Γ) (hb : 0 < β) (h : ℝ) (J L : Kern)
    (hC : R102FiniteComparator Γ β h (r102OrdinaryMark β J) (r102OrdinaryMark β L))
    (hsym : ∀ᵐ u ∂clock2, max 0 (J u-L u) = max 0 (J u.swap-L u.swap))
    {x z : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (hz : z ∈ Ioc (0:ℝ) 1) :
    r102RingConnected Γ β h (r102OrdinaryMark β J) (x,z) -
      r102RingCov Γ β (r102OrdinaryMark β L) (x,z) ≤
      β^2*∫ u, r102RingCov Γ β (r102OrdinaryMark β L) (x,u.1)*max 0 (J u-L u)*
        r102RingConnected Γ β h (r102OrdinaryMark β J) (u.2,z) ∂clock2 := by
  let K := r102OrdinaryMark β J
  let Q := r102OrdinaryMark β L
  have sc := r102_ordinary_positive_part β J L
  have se := (Measure.measurePreserving_swap (μ:=clock) (ν:=clock)).quasiMeasurePreserving.ae_eq_comp sc
  have hs : ∀ᵐ u ∂clock2, max 0 (K u-Q u) = max 0 (K u.swap-Q u.swap) := by
    filter_upwards [sc,se,hsym] with u a b c
    change max 0 (K u-Q u)=(β^2/2)*max 0 (J u-L u) at a
    change max 0 (K u.swap-Q u.swap)=(β^2/2)*max 0 (J u.swap-L u.swap) at b
    rw [a,b,c]
  refine (r102_actual_mixed_from_finite hg hb h K Q hC hs hx hz).trans_eq ?_
  have e : (fun u => r102RingCov Γ β Q (x,u.1)*max 0 (K u-Q u)*
      r102RingConnected Γ β h K (u.2,z)) =ᵐ[clock2]
        (fun u => (β^2/2) * (r102RingCov Γ β Q (x,u.1)*max 0 (J u-L u)*
          r102RingConnected Γ β h K (u.2,z))) := by
    filter_upwards [sc] with u a
    change max 0 (K u-Q u)=(β^2/2)*max 0 (J u-L u) at a
    rw [a]
    ring
  rw [integral_congr_ae e,integral_const_mul,← mul_assoc]
  ring

end SK
end
end

/- Upstream SKR102RingPeriodicEndpoint.lean -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β : ℝ} {n : ℕ}

def r102TwoRail (a b : Cube n) (t : ℝ) : Cube n := if t=0 then a else b

theorem r102_two_pin_sort : ({0,1} : Finset ℝ).sort (· ≤ ·) = [0,1] := by
  rw [Finset.sort_insert (· ≤ ·) (by simp) (by norm_num),Finset.sort_singleton]

theorem r102_closed_pin_zero (hg : 0 ≤ Γ) (hb : 0 < β) {a b : Cube n} (hne : b≠a) :
    freeLoops n Γ β (pinEvent β (r102TwoRail a b) {0,1}) = 0 := by
  have := free_prob hg hb n
  have d := r102_exact_pin_event_cycle hg hb (r102TwoRail a b) {0,1} r102_two_pin_sort
  have e : ((freeLoops n Γ β).real (pinEvent β (r102TwoRail a b) {0,1}) : ℂ) = 0 := by
    rw [d]
    simp [r102OrdPinChain,r102TwoRail,atUnit,propM_same,hne]
  have q : (freeLoops n Γ β).real (pinEvent β (r102TwoRail a b) {0,1}) = 0 :=
    Complex.ofReal_injective (e.trans Complex.ofReal_zero.symm)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).mp q

theorem r102_free_rail_periodic_ae (hg : 0 ≤ Γ) (hb : 0 < β) :
    ∀ᵐ p ∂freeLoops n Γ β, rail β p 0 = rail β p 1 := by
  have bad (a b : Cube n) (hne : b≠a) :
      ∀ᵐ p ∂freeLoops n Γ β, ¬ (rail β p 0 = a ∧ rail β p 1 = b) := by
    apply ae_iff.mpr
    have e : {p : History n | ¬ ¬ (rail β p 0 = a ∧ rail β p 1 = b)} =
        pinEvent β (r102TwoRail a b) {0,1} := by
      ext p
      simp [pinEvent,r102TwoRail]
    rw [e]
    exact r102_closed_pin_zero hg hb hne
  have tab : ∀ᵐ p ∂freeLoops n Γ β, ∀ a b : Cube n, b≠a →
      ¬(rail β p 0 = a ∧ rail β p 1 = b) := by
    simp only [ae_all_iff]
    intro a b
    by_cases h : b=a
    · simp [h]
    · exact fun _ => bad a b h
  filter_upwards [tab] with p hp
  by_contra h
  exact hp _ _ (Ne.symm h) ⟨rfl,rfl⟩

theorem r102_rail_zero (β : ℝ) (p : History n) : rail β p 0 = spinPath p 0 := by
  simp [rail,atUnit]

theorem r102_rail_one (β : ℝ) (p : History n) : rail β p 1 = spinPath p β := by
  simp [rail,atUnit]

theorem r102_true_spin_periodic_ae (hg : 0 ≤ Γ) (hb : 0 < β) :
    (fun p : History 1 => r102RingSpin β p 0) =ᵐ[freeLoops 1 Γ β] fun p => r102RingSpin β p 1 := by
  filter_upwards [r102_free_rail_periodic_ae (n:=1) hg hb] with p hp
  simp only [r102RingSpin,mul_zero,mul_one,spin]
  rw [← r102_rail_zero β p,← r102_rail_one β p,hp]

theorem r102_true_dyad_periodic_left_ae (hg : 0 ≤ Γ) (hb : 0 < β) (z : ℝ) :
    (fun p : History 1 => crossQ β p p (0,z)) =ᵐ[freeLoops 1 Γ β]
      fun p => crossQ β p p (1,z) := by
  filter_upwards [r102_free_rail_periodic_ae (n:=1) hg hb] with p hp
  simp only [crossQ,mul_zero,mul_one]
  rw [← r102_rail_zero β p,← r102_rail_one β p,hp]

theorem r102_true_dyad_periodic_right_ae (hg : 0 ≤ Γ) (hb : 0 < β) (x : ℝ) :
    (fun p : History 1 => crossQ β p p (x,0)) =ᵐ[freeLoops 1 Γ β]
      fun p => crossQ β p p (x,1) := by
  filter_upwards [r102_free_rail_periodic_ae (n:=1) hg hb] with p hp
  simp only [crossQ,mul_zero,mul_one]
  rw [← r102_rail_zero β p,← r102_rail_one β p,hp]

theorem r102_expoE_ae_congr {P : Type} [MeasurableSpace P] {μ : Measure P}
    {V f g : P → ℝ} (h : f=ᵐ[μ] g) : expoE μ V f=expoE μ V g := by
  unfold expoE
  congr 1
  exact integral_congr_ae (h.mono fun _ q => congrArg (Real.exp (V _) * ·) q)

theorem r102_ring_cov_wrap_left (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) (z : ℝ) :
    r102RingCov Γ β K (0,z) = r102RingCov Γ β K (1,z) :=
  r102_expoE_ae_congr (r102_true_dyad_periodic_left_ae hg hb z)

theorem r102_ring_cov_wrap_right (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) (x : ℝ) :
    r102RingCov Γ β K (x,0) = r102RingCov Γ β K (x,1) :=
  r102_expoE_ae_congr (r102_true_dyad_periodic_right_ae hg hb x)

theorem r102_ring_conn_wrap_left (hg : 0 ≤ Γ) (hb : 0 < β) (h : ℝ) (K : Kern) (z : ℝ) :
    r102RingConnected Γ β h K (0,z) = r102RingConnected Γ β h K (1,z) :=
  congrArg₂ (·-·) (r102_expoE_ae_congr (r102_true_dyad_periodic_left_ae hg hb z))
    (congrArg (·*_) (r102_expoE_ae_congr (r102_true_spin_periodic_ae hg hb)))

theorem r102_ring_conn_wrap_right (hg : 0 ≤ Γ) (hb : 0 < β) (h : ℝ) (K : Kern) (x : ℝ) :
    r102RingConnected Γ β h K (x,0) = r102RingConnected Γ β h K (x,1) :=
  congrArg₂ (·-·) (r102_expoE_ae_congr (r102_true_dyad_periodic_right_ae hg hb x))
    (congrArg (_ * ·) (r102_expoE_ae_congr (r102_true_spin_periodic_ae hg hb)))

/-- True circle identification: nothing is obtained by imposing endpoint
equality on an approximating measure. The genuinely closed quantum trace
assigns zero mass to disagreement at the two representations of the cut. -/
theorem r102_ordinary_mixed_closed_circle (hg : 0 < Γ) (hb : 0 < β) (h : ℝ) (J L : Kern)
    (hC : R102FiniteComparator Γ β h (r102OrdinaryMark β J) (r102OrdinaryMark β L))
    (hsym : ∀ᵐ u ∂clock2, max 0 (J u-L u) = max 0 (J u.swap-L u.swap))
    {x z : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    r102RingConnected Γ β h (r102OrdinaryMark β J) (x,z) -
      r102RingCov Γ β (r102OrdinaryMark β L) (x,z) ≤
      β^2*∫ u, r102RingCov Γ β (r102OrdinaryMark β L) (x,u.1)*max 0 (J u-L u)*
        r102RingConnected Γ β h (r102OrdinaryMark β J) (u.2,z) ∂clock2 := by
  have one : (1:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨zero_lt_one,le_rfl⟩
  have bound {a b : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hb' : b ∈ Ioc (0:ℝ) 1) :=
    r102_ordinary_mixed_from_finite hg hb h J L hC hsym ha hb'
  by_cases x0 : x=0
  · subst x
    simp only [r102_ring_cov_wrap_left hg.le hb,r102_ring_conn_wrap_left hg.le hb]
    by_cases z0 : z=0
    · subst z
      simp only [r102_ring_cov_wrap_right hg.le hb,r102_ring_conn_wrap_right hg.le hb]
      exact bound one one
    · exact bound one ⟨lt_of_le_of_ne hz.1 (Ne.symm z0),hz.2⟩
  · have hx' : x ∈ Ioc (0:ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm x0),hx.2⟩
    by_cases z0 : z=0
    · subst z
      simp only [r102_ring_cov_wrap_right hg.le hb,r102_ring_conn_wrap_right hg.le hb]
      exact bound hx' one
    · exact bound hx' ⟨lt_of_le_of_ne hz.1 (Ne.symm z0),hz.2⟩

end SK
end
end

/- Upstream SKR102RingZeroBias.lean -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK
open RandomCurrent

theorem r102_ising_sign_flip (b : Bool) : RandomCurrent.sign (!b) = -RandomCurrent.sign b := by
  cases b <;> norm_num [RandomCurrent.sign]

def r102FiniteGlobalFlip (V : Type*) : (V → Bool) ≃ (V → Bool) :=
  ⟨fun σ i => !(σ i),fun σ i => !(σ i),fun σ => funext fun i => by simp,
    fun σ => funext fun i => by simp⟩

theorem r102_ising_action_flip {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (s t : E → V)
    (J : E → ℝ) (σ : V → Bool) :
    biasedAction s t J (fun _=>0) (r102FiniteGlobalFlip V σ) = biasedAction s t J (fun _=>0) σ := by
  unfold biasedAction
  simp only [zero_mul,sum_const_zero,add_zero]
  exact sum_congr rfl (fun e _ => by
    simp [r102FiniteGlobalFlip,r102_ising_sign_flip,mul_assoc])

theorem r102_ising_magnetization_zero {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (s t : E → V) (J : E → ℝ) (x : V) :
    weightedBiasAvg s t J (fun _ => 0) (fun σ => RandomCurrent.sign (σ x)) = 0 := by
  let f (σ : V → Bool) := RandomCurrent.sign (σ x) * Real.exp (biasedAction s t J (fun _=>0) σ)
  have e (σ : V → Bool) : f (r102FiniteGlobalFlip V σ) = -f σ := by
    simp only [f,r102_ising_action_flip]
    change RandomCurrent.sign (!(σ x)) * _ = _
    rw [r102_ising_sign_flip,neg_mul]
  have q := (r102FiniteGlobalFlip V).sum_comp f
  simp_rw [e,Finset.sum_neg_distrib] at q
  have h : (∑ σ, f σ)=0 := by linarith
  unfold weightedBiasAvg
  change (∑ σ, f σ)/_ = 0
  rw [h,zero_div]

variable {Γ β : ℝ}

theorem r102_biased_mesh_spin_E_limit (hg : 0 ≤ Γ) (hb : 0 < β) (h : ℝ) (K : Kern)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    Tendsto (fun k => expoE (freeLoops 1 Γ β) (r102MeshTilt β h K k)
      (fun p => r102MeshSpin β k p x)) atTop
      (𝓝 (expoE (freeLoops 1 Γ β) (r102RingTilt β h K) (fun p => r102RingSpin β p x))) := by
  have := free_prob hg hb 1
  exact r102_normalized_expo_limit (r102_mesh_tilt_meas β h K)
    (fun k => Measurable.of_uncurry_right (f:=r102MeshSpin β k) (y:=x)
      (r102_mesh_spin_joint β k))
    (r102_mesh_tilt_cap β h K) (fun k p => (r102_mesh_spin_abs β k p x).le)
    (r102_ring_tilt_tame β h K) (r102_mesh_tilt_limit hb.le h K)
    (fun p => r102_mesh_spin_limit hb.le p hx)

theorem r102_mesh_zero_magnetization (hg : 0 < Γ) (hb : 0 < β) (K : Kern)
    {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (k : ℕ) :
    expoE (freeLoops 1 Γ β) (r102MeshTilt β 0 K k) (fun p => r102MeshSpin β k p x) = 0 := by
  obtain ⟨i,hi⟩ := r102_grid_cell_exists k hx
  obtain ⟨u,l,hs⟩ := r102_sorted_grid_nonempty k
  let E := r102BackboneEdges β k u u l
  have f (p : History 1) : r102MeshSpin β k p x =
      RandomCurrent.sign (r102GridSample β k p i) := r102_mesh_spin_on_cell β k p hi
  have h : r102IsingBias β 0 k = fun _=>0 := by funext j; simp [r102IsingBias]
  simp_rw [f]
  exact (r102_actual_ising_normalized hg hb 0 K k hs (fun σ => RandomCurrent.sign (σ i))).trans
    (show weightedBiasAvg (r102IsingLeft E) (r102IsingRight E) (r102IsingCoupling Γ K E)
      (r102IsingBias β 0 k) (fun σ => RandomCurrent.sign (σ i))=0 by
      rw [h]
      exact r102_ising_magnetization_zero (r102IsingLeft E) (r102IsingRight E) (r102IsingCoupling Γ K E) i)

theorem r102_ring_zero_magnetization (hg : 0 < Γ) (hb : 0 < β) (K : Kern)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    expoE (freeLoops 1 Γ β) (r102RingTilt β 0 K) (fun p => r102RingSpin β p x) = 0 := by
  have g {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) :
      expoE (freeLoops 1 Γ β) (r102RingTilt β 0 K) (fun p => r102RingSpin β p v) = 0 := by
    apply tendsto_nhds_unique (r102_biased_mesh_spin_E_limit hg.le hb 0 K (Ioc_subset_Icc_self hv))
    exact tendsto_const_nhds.congr (fun k => (r102_mesh_zero_magnetization hg hb K hv k).symm)
  by_cases h : x=0
  · subst x
    exact (r102_expoE_ae_congr (r102_true_spin_periodic_ae hg.le hb)).trans (g ⟨zero_lt_one,le_rfl⟩)
  · exact g ⟨lt_of_le_of_ne hx.1 (Ne.symm h),hx.2⟩

theorem r102_ring_zero_bias_connected (hg : 0 < Γ) (hb : 0 < β) (K : Kern)
    {y : ℝ × ℝ} (h1 : y.1 ∈ Icc (0:ℝ) 1) (_h2 : y.2 ∈ Icc (0:ℝ) 1) :
    r102RingConnected Γ β 0 K y = r102RingCov Γ β K y := by
  have e : r102RingTilt β 0 K = localMark (n:=1) β K := by
    funext p
    simp [r102RingTilt,r102RingBias]
  unfold r102RingConnected r102RingCov
  dsimp only
  rw [r102_ring_zero_magnetization hg hb K h1,zero_mul,sub_zero,e]

theorem r102_ring_cov_mark_limit (hg : 0 ≤ Γ) (hb : 0 < β)
    {D : ℕ → Kern} {K : Kern} (hd : Tendsto D atTop (𝓝 K))
    {M : ℝ} (hM : ∀ k, ‖D k‖ ≤ M) (y : ℝ × ℝ) :
    Tendsto (fun k => r102RingCov Γ β (D k) y) atTop (𝓝 (r102RingCov Γ β K y)) := by
  have := free_prob hg hb 1
  unfold r102RingCov
  apply r102_normalized_expo_limit (B:=M) (fun k => (local_tilt_tame β (D k) 1).1)
    (fun _ => Measurable.of_uncurry_right (f := fun p z => crossQ β p p z) (y:=y) (cross_joint 1 β))
    _ (fun _ p => cross_cap β p p y) (local_tilt_tame β K 1) _ (fun _ => tendsto_const_nhds)
  · intro k p
    rw [localMark,Nat.cast_one,one_mul]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm ..).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (cross_unit ..)).trans (hM k)))
  · intro p
    simp only [localMark,Nat.cast_one,one_mul]
    exact ((continuous_id.inner (continuous_const (y := Qblock β p))).continuousAt.tendsto).comp hd

end SK
end
end

/- Upstream SKSignedTerminalCurrent.lean -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK
open RandomCurrent

section Finite
variable {V E : Type*} [Fintype V] [Fintype E]

theorem r102_action_field_reverse (s t : E → V) (J : E → ℝ) (h : V → ℝ)
    (σ : V → Bool) : biasedAction s t J (fun i => -h i) (r102FiniteGlobalFlip V σ) =
      biasedAction s t J h σ := by
  unfold biasedAction
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp [r102FiniteGlobalFlip,r102_ising_sign_flip,mul_assoc]
  · apply Finset.sum_congr rfl
    intro i _
    simp [r102FiniteGlobalFlip,r102_ising_sign_flip]

variable [DecidableEq V]

theorem r102_weighted_field_reverse (s t : E → V) (J : E → ℝ) (h : V → ℝ)
    (f : (V → Bool) → ℝ) : weightedBiasAvg s t J (fun i => -h i) f =
      weightedBiasAvg s t J h (f ∘ r102FiniteGlobalFlip V) := by
  unfold weightedBiasAvg
  congr 1
  · let g (σ : V → Bool) := f σ * Real.exp (biasedAction s t J (fun i => -h i) σ)
    have e := (r102FiniteGlobalFlip V).sum_comp g
    simpa only [g,Function.comp_apply,r102_action_field_reverse] using e.symm
  · let g (σ : V → Bool) := Real.exp (biasedAction s t J (fun i => -h i) σ)
    have e := (r102FiniteGlobalFlip V).sum_comp g
    simpa only [g,r102_action_field_reverse] using e.symm

theorem r102_connected_field_reverse (s t : E → V) (J : E → ℝ) (h : V → ℝ)
    (x z : V) : biasedConnected s t J (fun i => -h i) x z = biasedConnected s t J h x z := by
  simp only [biasedConnected,r102_weighted_field_reverse]
  have one (i : V) : (fun (σ : V→Bool) => RandomCurrent.sign (σ i)) ∘ r102FiniteGlobalFlip V =
      (fun (σ : V→Bool) => - RandomCurrent.sign (σ i)) := by
    funext σ
    exact r102_ising_sign_flip (σ i)
  have two : (fun (σ : V→Bool) => RandomCurrent.sign (σ x)*RandomCurrent.sign (σ z)) ∘ r102FiniteGlobalFlip V =
      (fun (σ : V→Bool) => RandomCurrent.sign (σ x)*RandomCurrent.sign (σ z)) := by
    funext σ
    simp only [Function.comp_apply,show ∀ i, (r102FiniteGlobalFlip V σ) i = !(σ i) from fun _=>rfl,
      r102_ising_sign_flip,neg_mul_neg]
  have neg (i : V) : weightedBiasAvg s t J h (fun (σ : V→Bool)=>-RandomCurrent.sign (σ i)) =
      -weightedBiasAvg s t J h (fun (σ : V→Bool)=>RandomCurrent.sign (σ i)) := by
    unfold weightedBiasAvg
    simp only [neg_mul,Finset.sum_neg_distrib,neg_div]
  rw [two,one x,one z,neg x,neg z,neg_mul_neg]

end Finite

theorem r102_finite_response_field_reverse (Γ β h : ℝ) (J : Kern)
    {k : ℕ} (E : R102Backbone k) (x z : Fin (k+1)) :
    r102FiniteR Γ β (-h) J E x z = r102FiniteR Γ β h J E x z := by
  have e : r102IsingBias β (-h) k = fun i => -r102IsingBias β h k i := by
    funext i
    simp only [r102IsingBias,neg_mul]
  unfold r102FiniteR
  rw [e]
  let : DecidableEq (Fin (k+1)) := instDecidableEqFin (k+1)
  exact r102_connected_field_reverse (r102IsingLeft E) (r102IsingRight E)
    (r102IsingCoupling Γ J E) (r102IsingBias β h k) x z

theorem r102_finite_comparator_field_abs {Γ β h : ℝ} {J L : Kern}
    (hC : R102FiniteComparator Γ β |h| J L) : R102FiniteComparator Γ β h J L := by
  by_cases h₀ : 0≤h
  · simpa only [abs_of_nonneg h₀] using hC
  · rw [abs_of_neg (lt_of_not_ge h₀)] at hC
    unfold R102FiniteComparator at hC ⊢
    simpa only [r102_finite_response_field_reverse] using hC

theorem r102_ring_response_field_reverse {Γ β : ℝ} (hg : 0<Γ) (hb : 0<β)
    (h : ℝ) (J : Kern) {x z : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    r102RingConnected Γ β (-h) J (x,z) = r102RingConnected Γ β h J (x,z) := by
  have core {x z : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (hz : z ∈ Ioc (0:ℝ) 1) :
      r102RingConnected Γ β (-h) J (x,z) = r102RingConnected Γ β h J (x,z) := by
    have a := r102_biased_mesh_connected_limit hg.le hb (-h) J (y:=(x,z))
      (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self hz)
    have b := r102_biased_mesh_connected_limit hg.le hb h J (y:=(x,z))
      (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self hz)
    apply tendsto_nhds_unique a
    refine b.congr fun k => ?_
    obtain ⟨i,hi⟩ := r102_grid_cell_exists k hx
    obtain ⟨j,hj⟩ := r102_grid_cell_exists k hz
    obtain ⟨u,l,hs⟩ := r102_sorted_grid_nonempty k
    rw [r102_actual_ising_connected hg hb h J k hs hi hj,
      r102_actual_ising_connected hg hb (-h) J k hs hi hj]
    exact (r102_finite_response_field_reverse Γ β h J _ i j).symm
  have o : (1:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨zero_lt_one,le_rfl⟩
  by_cases x0 : x=0
  · subst x
    simp only [r102_ring_conn_wrap_left hg.le hb]
    by_cases z0 : z=0
    · subst z
      simp only [r102_ring_conn_wrap_right hg.le hb]
      exact core o o
    · exact core o ⟨lt_of_le_of_ne hz.1 (Ne.symm z0),hz.2⟩
  · have hx' : x ∈ Ioc (0:ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm x0),hx.2⟩
    by_cases z0 : z=0
    · subst z
      simp only [r102_ring_conn_wrap_right hg.le hb]
      exact core hx' o
    · exact core hx' ⟨lt_of_le_of_ne hz.1 (Ne.symm z0),hz.2⟩

/-- The all-real terminal bias comparison needs only the genuine finite
    current bound at the corresponding nonnegative bias. -/
theorem r102_ordinary_mixed_signed_circle {Γ β : ℝ} (hg : 0<Γ) (hb : 0<β)
    (h : ℝ) (J L : Kern)
    (hC : R102FiniteComparator Γ β |h| (r102OrdinaryMark β J) (r102OrdinaryMark β L))
    (hsym : ∀ᵐ u ∂clock2, max 0 (J u-L u) = max 0 (J u.swap-L u.swap))
    {x z : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    r102RingConnected Γ β h (r102OrdinaryMark β J) (x,z) -
      r102RingCov Γ β (r102OrdinaryMark β L) (x,z) ≤
      β^2*∫ u, r102RingCov Γ β (r102OrdinaryMark β L) (x,u.1)*max 0 (J u-L u)*
        r102RingConnected Γ β h (r102OrdinaryMark β J) (u.2,z) ∂clock2 :=
  r102_ordinary_mixed_closed_circle hg hb h J L (r102_finite_comparator_field_abs hC) hsym hx hz

end SK
end
end

/- Upstream SKMixedCurrentUpperSplit.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
open scoped ENNReal
namespace SK.RandomCurrent

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def belowEquiv (n : E→ℕ) : CountBelow n ≃ (∀ e : E,Fin (n e+1)) where
  toFun k e := ⟨k.1 e,Nat.lt_succ_of_le (k.2 e)⟩
  invFun f := ⟨fun e=>f e,fun e=>Nat.le_of_lt_succ (f e).2⟩
  left_inv _k := Subtype.ext rfl
  right_inv _f := funext fun _e=>Fin.ext rfl

omit [DecidableEq E] in
theorem countWeight_split_below {L D : E→ℝ} (hL : ∀ e,0≤L e) (hD : ∀ e,0≤D e)
    (n : E→ℕ) :
    countWeight (L+D) n =
      ∑' k : CountBelow n,countWeight L k.1 * countWeight D (n-k.1) := by
  rw [countWeight_split hL hD]
  let _ : Fintype (CountBelow n) := Fintype.ofEquiv (∀ e : E,Fin (n e+1)) (belowEquiv n).symm
  let W : ∀ e : E,Fin (n e+1)→ℝ≥0∞ := fun e j =>
    ENNReal.ofReal (edgeWeight (L e) j)*ENNReal.ofReal (edgeWeight (D e) (n e-j))
  have hh (e : E) :
      (∑ j∈range (n e+1),ENNReal.ofReal (edgeWeight (L e) j)*
        ENNReal.ofReal (edgeWeight (D e) (n e-j))) = ∑ j : Fin (n e+1),W e j := by
    rw [sum_fin_eq_sum_range]
    apply sum_congr rfl
    intro j hj
    rw [dif_pos (mem_range.mp hj)]
  simp_rw [hh]
  rw [Fintype.prod_sum,tsum_fintype]
  symm
  apply Fintype.sum_equiv (belowEquiv n)
  intro k
  exact (prod_mul_distrib).symm

omit [DecidableEq E] in
/-- The full marked set is preserved by splitting the actual upper-law
    edge intensity into its common and surplus labels. -/
theorem upperSource_partition_split (s t : E→V) {L D : E→ℝ}
    (hL : ∀ e,0≤L e) (hD : ∀ e,0≤D e) (B : V→ZMod 2) :
    currentPartition s t (L+D) B =
      ∑' q : E→ℕ,∑' r : E→ℕ,
        if countSource s t q+countSource s t r=B then countWeight L q*countWeight D r else 0 := by
  let W : ((E→ℕ)×(E→ℕ))→ℝ≥0∞ := fun u=>
    if countSource s t u.1+countSource s t u.2=B then countWeight L u.1*countWeight D u.2 else 0
  change (∑' n : E→ℕ,if countSource s t n=B then countWeight (L+D) n else 0) =
    ∑' q,∑' r,W (q,r)
  rw [← ENNReal.tsum_prod' (f:=W),← Equiv.tsum_eq (countPairEquiv (E:=E)).symm W,
    ENNReal.tsum_sigma' (fun z=>W (countPairEquiv.symm z))]
  apply tsum_congr
  intro n
  have hs (k : CountBelow n) : countSource s t k.1+countSource s t (n-k.1)=countSource s t n := by
    rw [← countSource_add]
    congr 1
    exact funext fun e=>Nat.add_sub_of_le (k.2 e)
  simp only [W,countPairEquiv,Equiv.coe_fn_symm_mk]
  simp_rw [hs]
  by_cases h : countSource s t n=B
  · simp only [h,if_true]
    exact countWeight_split_below hL hD n
  · simp [h]

end SK.RandomCurrent
end
end

/- Upstream SKMixedActualProduct.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
open scoped ENNReal
namespace SK.RandomCurrent

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype V] [DecidableEq V] in
theorem add_charge_iff (A B C : V→ZMod 2) : A+C=B ↔ A=B+C := by
  constructor <;> intro h
  · rw [← h,toggle_twice]
  · rw [h,toggle_twice]

omit [Fintype V] [DecidableEq E] in
theorem colorMass_residual (s t : E→V) (L : E→ℝ) (n : E→ℕ)
    (A B C : V→ZMod 2) : colorMass s t L n A B C=colorMass s t L n A (B+C) 0 := by
  unfold colorMass
  simp only [add_zero,add_charge_iff _ B C]

omit [DecidableEq E] in
theorem split_upper_residual (s t : E→V) {L D : E→ℝ}
    (hL : ∀ e,0≤L e) (hD : ∀ e,0≤D e) (B : V→ZMod 2) :
    currentPartition s t (L+D) B =
      ∑' r : E→ℕ,countWeight D r * currentPartition s t L (B+countSource s t r) := by
  rw [upperSource_partition_split s t hL hD]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro r
  change (∑' q : E→ℕ,
    if countSource s t q+countSource s t r=B then countWeight L q*countWeight D r else 0) =
    countWeight D r * ∑' q : E→ℕ,if countSource s t q=B+countSource s t r then countWeight L q else 0
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro q
  simp only [add_charge_iff (countSource s t q) B (countSource s t r)]
  split <;> simp [mul_comm]

/-- Exact mixed ordered product on the common colors and independent
    upper-law surplus, with the literal source charges A and B. -/
theorem mixed_source_product (s t : E→V) {L D : E→ℝ}
    (hL : ∀ e,0≤L e) (hD : ∀ e,0≤D e) (A B : V→ZMod 2) :
    currentPartition s t L A * currentPartition s t (L+D) B =
      ∑' r : E→ℕ,∑' n : E→ℕ,countWeight D r * colorMass s t L n A B (countSource s t r) := by
  rw [split_upper_residual s t hL hD,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro r
  rw [mul_left_comm,sameLaw_source_product s t hL,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [colorMass_residual s t L n A B (countSource s t r)]

end SK.RandomCurrent
end
end

/- Upstream SKMixedActualExit.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
open scoped ENNReal
namespace SK.RandomCurrent

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def CommonHit (s t : E→V) (n : E→ℕ) (x y : V) :=
  Nonempty (CommonWalk (CopyS s n) (CopyS t n) x y)

omit [Fintype E] [DecidableEq E] in
theorem copy_count_all (n : E→ℕ) : redCount (1 : Copies n→ZMod 2)=n := by
  funext e
  simp [redCount,redCopies]

omit [Fintype V] [DecidableEq E] in
theorem copy_all_sources (s t : E→V) (n : E→ℕ) :
    sources (CopyS s n) (CopyS t n) 1=countSource s t n := by
  rw [CopyS,CopyS,copy_count_sources,copy_count_all]

omit [Fintype V] [DecidableEq E] in
theorem total_actual_source (s t : E→V) (n r : E→ℕ) (A B : V→ZMod 2)
    (f : Copies n→ZMod 2)
    (hA : sources (CopyS s n) (CopyS t n) f=A)
    (hB : sources (CopyS s n) (CopyS t n) (blueColor f)+countSource s t r=B) :
    countSource s t (n+r)=A+B := by
  have hf : f+blueColor f=1 := by
    funext p
    change f p+(1+f p)=1
    calc
      _ = 1+(f p+f p) := by abel
      _ = 1 := by rw [modtwo_cancel,add_zero]
  rw [countSource_add,← copy_all_sources,← hf,sources_add,add_assoc,hA,hB]

omit [DecidableEq E] in
theorem actual_first_surplus (s t : E→V) (n r : E→ℕ) (x y : V)
    (hxy : ¬CommonHit s t n x y) (hsrc : countSource s t (n+r)=pairSource x y) :
    ∃ e : E,0<r e ∧
      ((CommonHit s t n x (s e) ∧ ¬CommonHit s t n x (t e)) ∨
      (CommonHit s t n x (t e) ∧ ¬CommonHit s t n x (s e))) := by
  obtain ⟨w⟩ := source_pair_connected (CopyS s (n+r)) (CopyS t (n+r)) x y
    ((copy_all_sources s t _).trans hsrc)
  have hx : CommonHit s t n x x := ⟨.nil x⟩
  obtain ⟨j,hj⟩ := first_edge_exit w hx hxy
  have hm : n j.1=0 := by
    by_contra hn
    let e : Copies n := ⟨j.1,⟨0,Nat.pos_of_ne_zero hn⟩⟩
    have he := reach_edge_same_component (s:=CopyS s n) (t:=CopyS t n) (x:=x) e
    rcases hj with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact hb (he.mp ha)
    · exact ha (he.mpr hb)
  have hj' : j.2.1<n j.1+r j.1 := j.2.2
  refine ⟨j.1,by omega,hj⟩

def singleMult (e : E) (i : E) : ℕ := if i=e then 1 else 0

def afterPeel (r : E→ℕ) (e : E) : E→ℕ := r-singleMult e

omit [Fintype E] in
theorem add_back_peel (r : E→ℕ) (e : E) (hr : 0<r e) :
    afterPeel r e+singleMult e=r := by
  funext i
  by_cases hi : i=e
  · subst i
    simpa [afterPeel,singleMult] using (Nat.sub_add_cancel hr : r e-1+1=r e)
  · simp [afterPeel,singleMult,hi]

omit [Fintype V] in
theorem source_singleMult (s t : E→V) (e : E) :
    countSource s t (singleMult e)=pairSource (s e) (t e) := by
  unfold countSource
  simp_rw [singleMult,apply_ite (fun z : ℕ=>(z:ZMod 2)),Nat.cast_one,Nat.cast_zero]
  exact source_one_copy s t e

omit [Fintype V] in
theorem source_afterPeel (s t : E→V) (r : E→ℕ) (e : E) (hr : 0<r e) :
    countSource s t r=countSource s t (afterPeel r e)+pairSource (s e) (t e) := by
  calc
    _ = countSource s t (afterPeel r e+singleMult e) :=
      congrArg (countSource s t) (add_back_peel r e hr).symm
    _ = _ := by rw [countSource_add,source_singleMult]

theorem surplus_weight_shift {D : E→ℝ} (hD : ∀ e,0≤D e) (r : E→ℕ) (e : E) :
    countWeight D (r+singleMult e) ≤ ENNReal.ofReal (D e)*countWeight D r := by
  unfold countWeight
  rw [← mul_prod_erase univ _ (mem_univ e),← mul_prod_erase univ _ (mem_univ e)]
  have hw : (∏ i ∈ univ.erase e,ENNReal.ofReal (edgeWeight (D i) ((r+singleMult e) i))) =
      ∏ i ∈ univ.erase e,ENNReal.ofReal (edgeWeight (D i) (r i)) := by
    apply prod_congr rfl
    intro i hi
    simp [singleMult,ne_of_mem_erase hi]
  rw [hw,← mul_assoc]
  gcongr
  simp only [Pi.add_apply,singleMult]
  rw [← ENNReal.ofReal_mul (hD e)]
  exact ENNReal.ofReal_le_ofReal (peel_bound (hD e) (r e))

theorem actual_peel_weight {D : E→ℝ} (hD : ∀ e,0≤D e) (r : E→ℕ) (e : E) (hr : 0<r e) :
    countWeight D r≤ENNReal.ofReal (D e)*countWeight D (afterPeel r e) := by
  simpa only [add_back_peel r e hr] using surplus_weight_shift hD (afterPeel r e) e

end SK.RandomCurrent
end
end

/- Upstream SKCurrentActualGhostNumerator.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
open scoped ENNReal
namespace SK.RandomCurrent

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def ghostCutMass (s t : E→V) (L : E→ℝ) (x y g : V) : ℝ≥0∞ :=
  ∑' n : E→ℕ,if Nonempty (CommonWalk (CopyS s n) (CopyS t n) y g) then 0 else
    colorMass s t L n (pairSource x y) 0 0

/-- The connected two-point numerator is exactly the part of the
    true doubled current partition whose endpoints avoid the ghost
    component. The combination below has no infinite subtraction. -/
theorem ghost_numerator_split (s t : E→V) {L : E→ℝ} (hL : ∀ e,0≤L e) (x y g : V) :
    currentPartition s t L (pairSource x g) * currentPartition s t L (pairSource y g) +
      ghostCutMass s t L x y g =
      currentPartition s t L (pairSource x y) * currentPartition s t L 0 := by
  rw [sameLaw_source_product s t hL,sameLaw_source_product s t hL,ghostCutMass,
    ← ENNReal.tsum_add]
  apply tsum_congr
  intro n
  have h :=
    fixed_ghost_switch (CopyS s n) (CopyS t n) x y g
  have hc : colorMass s t L n (pairSource x g) (pairSource y g) 0 =
      if Nonempty (CommonWalk (CopyS s n) (CopyS t n) y g) then
        colorMass s t L n (pairSource x y) 0 0 else 0 := by
    unfold colorMass
    simp only [add_zero]
    rw [show Nat.card {f : Copies n→ZMod 2 // sources (CopyS s n) (CopyS t n) f=pairSource x g ∧
        sources (CopyS s n) (CopyS t n) (blueColor f)=pairSource y g} =
          Nat.card (ColorSector (CopyS s n) (CopyS t n) (pairSource x g) (pairSource y g)) from rfl]
    rw [h]
    split <;> simp [ColorSector]
  rw [hc]
  split <;> simp

theorem ghostCutMass_ne_top (s t : E→V) {L : E→ℝ} (hL : ∀ e,0≤L e)
    (x y g : V) : ghostCutMass s t L x y g≠⊤ := by
  have h := ghost_numerator_split s t hL x y g
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (currentPartition_ne_top s t hL _)
    (currentPartition_ne_top s t hL _))
  exact h ▸ le_add_self

theorem ghostCut_normalized (s t : E→V) {L : E→ℝ} (hL : ∀ e,0≤L e) (x y g : V) :
    currentMoment s t L (pairSource x y) -
        currentMoment s t L (pairSource x g) * currentMoment s t L (pairSource y g) =
      (ghostCutMass s t L x y g).toReal / (currentPartition s t L 0).toReal^2 := by
  have h := congrArg ENNReal.toReal (ghost_numerator_split s t hL x y g)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (currentPartition_ne_top s t hL _)
    (currentPartition_ne_top s t hL _)) (ghostCutMass_ne_top s t hL _ _ _)] at h
  simp only [ENNReal.toReal_mul] at h
  have hp := (empty_current_toReal_pos s t hL).ne'
  unfold currentMoment
  apply (eq_div_iff (pow_ne_zero _ hp)).2
  field_simp
  linarith only [h]

end SK.RandomCurrent
end
end

/- Upstream SKCurrentPhysicalConnected.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
open scoped ENNReal
namespace SK.RandomCurrent

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Exact arbitrary sitewise bias connected finite Ising response as the
    normalized nonnegative mass of actual ghost-avoiding doubled currents. -/
theorem actual_biased_connected_eq_cut (s t : E→V) {J : E→ℝ} {h : V→ℝ}
    (hJ : ∀ e,0≤J e) (hh : ∀ x,0≤h x) (x y : V) :
    biasedConnected s t J h x y =
      (ghostCutMass (ghostL s) (ghostR t) (ghostCoupling J h) (some x) (some y) none).toReal /
        (currentPartition (ghostL s) (ghostR t) (ghostCoupling J h) 0).toReal^2 := by
  have hg (e : E⊕V) : 0≤ghostCoupling J h e := by
    cases e with
    | inl e => exact hJ e
    | inr x => exact hh x
  rw [biased_connected_ghost_current s t hJ hh]
  rw [pair_swap none (some x),pair_swap none (some y),ghostCut_normalized _ _ hg]

theorem actual_biased_connected_nonneg (s t : E→V) {J : E→ℝ} {h : V→ℝ}
    (hJ : ∀ e,0≤J e) (hh : ∀ x,0≤h x) (x y : V) :
    0 ≤ biasedConnected s t J h x y := by
  rw [actual_biased_connected_eq_cut s t hJ hh]
  positivity

end SK.RandomCurrent
end
end

/- Upstream SKCurrentGhostComponent.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
open scoped ENNReal
namespace SK.RandomCurrent

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def currentComponent (s t : E→V) (n : E→ℕ) (g : V) : Finset V :=
  univ.filter (fun x => CommonHit s t n g x)

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem mem_currentComponent (s t : E→V) (n : E→ℕ) (g x : V) :
    x∈currentComponent s t n g ↔ CommonHit s t n g x := by
  simp [currentComponent]

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem root_mem_currentComponent (s t : E→V) (n : E→ℕ) (g : V) :
    g∈currentComponent s t n g :=
  (mem_currentComponent s t n g g).2 ⟨.nil g⟩

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem active_endpoints_same_component (s t : E→V) (n : E→ℕ) (g : V) (e : E)
    (he : 0<n e) :
    s e∈currentComponent s t n g ↔ t e∈currentComponent s t n g := by
  simp only [mem_currentComponent]
  exact reach_edge_same_component (s:=CopyS s n) (t:=CopyS t n) (x:=g) ⟨e,⟨0,he⟩⟩

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem current_component_boundary_zero (s t : E→V) (n : E→ℕ) (g : V) (e : E)
    (he : ¬(s e∈currentComponent s t n g ↔ t e∈currentComponent s t n g)) : n e=0 :=
  Nat.eq_zero_of_not_pos fun hp=>he (active_endpoints_same_component s t n g e hp)

def insideEdge (s t : E→V) (S : Finset V) (e : E) := s e∈S ∧ t e∈S

def outsideEdge (s t : E→V) (S : Finset V) (e : E) := s e∉S ∧ t e∉S

def countMask (P : E→Prop) (n : E→ℕ) (e : E) : ℕ := if P e then n e else 0

def couplingMask (P : E→Prop) (L : E→ℝ) (e : E) : ℝ := if P e then L e else 0

omit [Fintype E] [DecidableEq E] in
theorem count_component_decomposition (s t : E→V) (n : E→ℕ) (g : V) :
    countMask (insideEdge s t (currentComponent s t n g)) n+
      countMask (outsideEdge s t (currentComponent s t n g)) n=n := by
  funext e
  by_cases hS : s e∈currentComponent s t n g
  · by_cases hT : t e∈currentComponent s t n g
    · simp [countMask,insideEdge,outsideEdge,hS,hT]
    · have he := current_component_boundary_zero s t n g e (by simp [hS,hT])
      simp [countMask,insideEdge,outsideEdge,hS,hT,he]
  · by_cases hT : t e∈currentComponent s t n g
    · have he := current_component_boundary_zero s t n g e (by simp [hS,hT])
      simp [countMask,insideEdge,outsideEdge,hS,hT,he]
    · simp [countMask,insideEdge,outsideEdge,hS,hT]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem exact_countWeight_partition_on_cut (P Q : E→Prop) (hPQ : ∀ e,¬(P e∧Q e))
    (L : E→ℝ) (n : E→ℕ) (h0 : ∀ e,¬P e→¬Q e→n e=0) :
    countWeight L n =
      countWeight (couplingMask P L) (countMask P n) *
        countWeight (couplingMask Q L) (countMask Q n) := by
  unfold countWeight
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  by_cases hP : P e
  · have hQ : ¬Q e := fun hp=>hPQ e ⟨hP,hp⟩
    simp [countMask,couplingMask,hP,hQ,edgeWeight]
  · by_cases hQ : Q e
    · simp [countMask,couplingMask,hP,hQ,edgeWeight]
    · simp [countMask,couplingMask,hP,hQ,h0 e hP hQ,edgeWeight]

omit [DecidableEq E] in
theorem ghost_component_countWeight_split (s t : E→V) (L : E→ℝ) (n : E→ℕ) (g : V) :
    countWeight L n =
      countWeight (couplingMask (insideEdge s t (currentComponent s t n g)) L)
        (countMask (insideEdge s t (currentComponent s t n g)) n) *
      countWeight (couplingMask (outsideEdge s t (currentComponent s t n g)) L)
        (countMask (outsideEdge s t (currentComponent s t n g)) n) := by
  apply exact_countWeight_partition_on_cut
  · rintro e ⟨hi,ho⟩
    exact ho.1 hi.1
  · intro e hi ho
    exact current_component_boundary_zero s t n g e (fun hh=>by
      by_cases hS : s e∈currentComponent s t n g
      · exact hi ⟨hS,hh.mp hS⟩
      · exact ho ⟨hS,fun hT=>hS (hh.mpr hT)⟩)

end SK.RandomCurrent
end
end

/- Upstream SKCurrentGhostRawPair.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
open scoped ENNReal
namespace SK.RandomCurrent

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def pairCountMass (s t : E→V) (L : E→ℝ) (A B : V→ZMod 2)
    (P : (E→ℕ)→Prop) : ℝ≥0∞ :=
  ∑' m : E→ℕ,∑' n : E→ℕ,
    if countSource s t m=A ∧ countSource s t n=B ∧ P (m+n) then
      countWeight L m * countWeight L n else 0

theorem actual_pairCountMass_reindexed (s t : E→V) {L : E→ℝ} (hL : ∀ e,0≤L e)
    (A B : V→ZMod 2) (P : (E→ℕ)→Prop) :
    pairCountMass s t L A B P = ∑' k : E→ℕ,if P k then colorMass s t L k A B 0 else 0 := by
  let W : ((E→ℕ)×(E→ℕ))→ℝ≥0∞ := fun z=>
    if countSource s t z.1=A ∧ countSource s t z.2=B ∧ P (z.1+z.2) then
      countWeight L z.1 * countWeight L z.2 else 0
  change (∑' m,∑' n,W (m,n)) = _
  rw [← ENNReal.tsum_prod' (f:=W),← Equiv.tsum_eq (countPairEquiv (E:=E)).symm W,
    ENNReal.tsum_sigma' (fun z=>W (countPairEquiv.symm z))]
  apply tsum_congr
  intro k
  have hAll (r : CountBelow k) : r.1+(k-r.1)=k := funext fun e=>Nat.add_sub_of_le (r.2 e)
  by_cases hp : P k
  · rw [if_pos hp,colorMass_reindexed s t hL]
    apply tsum_congr
    intro r
    simp [W,countPairEquiv,hAll r,hp]
  · rw [if_neg hp]
    exact ENNReal.tsum_eq_zero.2 (fun r=>by simp [W,countPairEquiv,hAll r,hp])

noncomputable def CommonWalk.reverse {s t : E→V} : {x y : V}→CommonWalk s t x y→CommonWalk s t y x
  | _,_, .nil x=>.nil x
  | _,_, .fwd e w=>w.reverse.append (.rev e (.nil _))
  | _,_, .rev e w=>w.reverse.append (.fwd e (.nil _))

theorem ghostCut_mass_raw_pair (s t : E→V) {L : E→ℝ} (hL : ∀ e,0≤L e) (x y g : V) :
    ghostCutMass s t L x y g =
      pairCountMass s t L (pairSource x y) 0 (fun n=>y∉currentComponent s t n g) := by
  rw [actual_pairCountMass_reindexed s t hL]
  unfold ghostCutMass
  apply tsum_congr
  intro n
  have rev : CommonHit s t n y g ↔ CommonHit s t n g y := by
    constructor
    · rintro ⟨w⟩
      exact ⟨w.reverse⟩
    · rintro ⟨w⟩
      exact ⟨w.reverse⟩
  rw [mem_currentComponent,← rev]
  by_cases h : CommonHit s t n y g
  · simp [CommonHit] at h
    simp [h,CommonHit]
  · simp [CommonHit] at h
    simp [h,CommonHit]

theorem total_empty_mass_raw_pair (s t : E→V) {L : E→ℝ} (hL : ∀ e,0≤L e) :
    currentPartition s t L 0 * currentPartition s t L 0 =
      pairCountMass s t L 0 0 (fun _=>True) := by
  rw [sameLaw_source_product s t hL,actual_pairCountMass_reindexed s t hL]
  simp

end SK.RandomCurrent
end
end

/- Upstream SKCurrentGhostMask.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
open scoped ENNReal
namespace SK.RandomCurrent

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

abbrev SupportedCounts (P : E→Prop) := {n : E→ℕ // ∀ e,¬P e→n e=0}

abbrev CleanCutCounts (P Q : E→Prop) := {n : E→ℕ // ∀ e,¬P e→¬Q e→n e=0}

def countCutEquiv (P Q : E→Prop) (hPQ : ∀ e,¬(P e∧Q e)) :
    CleanCutCounts P Q ≃ SupportedCounts P × SupportedCounts Q where
  toFun n := (⟨countMask P n.1,fun e h=>by simp [countMask,h]⟩,
    ⟨countMask Q n.1,fun e h=>by simp [countMask,h]⟩)
  invFun n := ⟨n.1.1+n.2.1,fun e hp hq=>by simp [n.1.2 e hp,n.2.2 e hq]⟩
  left_inv n := by
    apply Subtype.ext
    funext e
    by_cases hp : P e
    · have hq : ¬Q e := fun h=>hPQ e ⟨hp,h⟩
      simp [countMask,hp,hq]
    · by_cases hq : Q e
      · simp [countMask,hp,hq]
      · simp [countMask,hp,hq,n.2 e hp hq]
  right_inv n := by
    apply Prod.ext <;> apply Subtype.ext <;> funext e
    · by_cases hp : P e
      · have hq : ¬Q e := fun h=>hPQ e ⟨hp,h⟩
        simp [countMask,hp,n.2.2 e hq]
      · simp [countMask,hp,n.1.2 e hp]
    · by_cases hq : Q e
      · have hp : ¬P e := fun h=>hPQ e ⟨h,hq⟩
        simp [countMask,hq,n.1.2 e hp]
      · simp [countMask,hq,n.2.2 e hq]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem masked_countWeight_eq (P : E→Prop) (L : E→ℝ) (n : SupportedCounts P) :
    countWeight (couplingMask P L) n.1=countWeight L n.1 := by
  unfold countWeight
  apply prod_congr rfl
  intro e _
  by_cases he : P e
  · simp [couplingMask,he]
  · simp [couplingMask,he,n.2 e he,edgeWeight]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem masked_countWeight_zero (P : E→Prop) (L : E→ℝ) (n : E→ℕ)
    (h : ¬∀ e,¬P e→n e=0) :
    countWeight (couplingMask P L) n=0 := by
  push Not at h
  obtain ⟨e,he,hn⟩ := h
  unfold countWeight
  apply prod_eq_zero (mem_univ e)
  simp [couplingMask,he,edgeWeight,hn]

omit [DecidableEq E] in
theorem partition_masked (s t : E→V) (P : E→Prop) (L : E→ℝ) (A : V→ZMod 2) :
    currentPartition s t (couplingMask P L) A =
      ∑' n : SupportedCounts P,if countSource s t n.1=A then countWeight L n.1 else 0 := by
  let S : Set (E→ℕ) := {n | ∀ e,¬P e→n e=0}
  change (∑' n : E→ℕ,if countSource s t n=A then countWeight (couplingMask P L) n else 0) =
      (∑' n : ↥S,if countSource s t n.1=A then countWeight L n.1 else 0)
  rw [_root_.tsum_subtype S (fun n=>if countSource s t n=A then countWeight L n else 0)]
  apply tsum_congr
  intro n
  by_cases h : n∈S
  · rw [Set.indicator_of_mem h,masked_countWeight_eq P L (⟨n,h⟩:SupportedCounts P)]
  · rw [Set.indicator_of_notMem h,masked_countWeight_zero P L n h]
    split <;> rfl

omit [Fintype V] [DecidableEq E] in
theorem countSource_support_inside (s t : E→V) (S : Finset V)
    (n : SupportedCounts (insideEdge s t S)) (v : V) (hv : v∉S) :
    countSource s t n.1 v=0 := by
  unfold countSource sources
  apply sum_eq_zero
  intro e _
  by_cases he : insideEdge s t S e
  · have hs : v≠s e := fun h=>hv (h ▸ he.1)
    have ht : v≠t e := fun h=>hv (h ▸ he.2)
    simp [pairSource,hs,ht]
  · simp [n.2 e he]

omit [Fintype V] [DecidableEq E] in
theorem countSource_support_outside (s t : E→V) (S : Finset V)
    (n : SupportedCounts (outsideEdge s t S)) (v : V) (hv : v∈S) :
    countSource s t n.1 v=0 := by
  unfold countSource sources
  apply sum_eq_zero
  intro e _
  by_cases he : outsideEdge s t S e
  · have hs : v≠s e := fun h=>he.1 (h ▸ hv)
    have ht : v≠t e := fun h=>he.2 (h ▸ hv)
    simp [pairSource,hs,ht]
  · simp [n.2 e he]

end SK.RandomCurrent
end
end

/- Upstream SKCurrentGhostWalk.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
namespace SK.RandomCurrent

variable {V E : Type*}

noncomputable def CommonWalk.transport {I K : Type*} {s t : I→V} {s' t' : K→V}
    (f : I→K) (hs : ∀ e,s' (f e)=s e) (ht : ∀ e,t' (f e)=t e) :
    {x y : V}→CommonWalk s t x y→CommonWalk s' t' x y
  | _,_, .nil x => .nil x
  | _,y, .fwd e w => by
    have wt := CommonWalk.transport f hs ht w
    have wt' : CommonWalk s' t' (t' (f e)) y := by simpa [ht] using wt
    simpa [hs] using (CommonWalk.fwd (f e) wt')
  | _,y, .rev e w => by
    have wt := CommonWalk.transport f hs ht w
    have wt' : CommonWalk s' t' (s' (f e)) y := by simpa [hs] using wt
    simpa [ht] using (CommonWalk.rev (f e) wt')

def splitCopies {i o : E→ℕ} (e : Copies (i+o)) : Copies i ⊕ Copies o :=
  Fin.addCases (fun j=>.inl ⟨e.1,j⟩) (fun j=>.inr ⟨e.1,j⟩) e.2

theorem splitCopies_endpoint (s : E→V) {i o : E→ℕ} (e : Copies (i+o)) :
    Sum.elim (CopyS s i) (CopyS s o) (splitCopies e)=CopyS s (i+o) e := by
  obtain ⟨a,e⟩ := e
  change Fin (i a+o a) at e
  induction e using Fin.addCases with
  | left k => simp [splitCopies,CopyS]
  | right k => simp [splitCopies,CopyS]

def includeLeftCopies {i o : E→ℕ} (e : Copies i) : Copies (i+o) :=
  ⟨e.1,e.2.castAdd (o e.1)⟩

def includeRightCopies {i o : E→ℕ} (e : Copies o) : Copies (i+o) :=
  ⟨e.1,e.2.natAdd (i e.1)⟩

theorem inside_of_copy {s t : E→V} {S : Finset V} [DecidableEq V]
    (i : SupportedCounts (insideEdge s t S)) (e : Copies i.1) : insideEdge s t S e.1 := by
  by_contra h
  have he := e.2.2
  exact Nat.not_lt_zero _ (he.trans_le (i.2 e.1 h).le)

theorem outside_of_copy {s t : E→V} {S : Finset V} [DecidableEq V]
    (o : SupportedCounts (outsideEdge s t S)) (e : Copies o.1) : outsideEdge s t S e.1 := by
  by_contra h
  have he := e.2.2
  exact Nat.not_lt_zero _ (he.trans_le (o.2 e.1 h).le)

theorem sum_walk_stays_inside (s t : E→V) (S : Finset V) [DecidableEq V]
    (i : SupportedCounts (insideEdge s t S)) (o : SupportedCounts (outsideEdge s t S))
    {x y : V}
    (w : CommonWalk (Sum.elim (CopyS s i.1) (CopyS s o.1))
      (Sum.elim (CopyS t i.1) (CopyS t o.1)) x y) (hx : x∈S) :
    y∈S ∧ CommonHit s t i.1 x y := by
  induction w with
  | nil x => exact ⟨hx,⟨.nil x⟩⟩
  | fwd e w ih =>
    rcases e with k|k
    · obtain ⟨hy,⟨q⟩⟩ := ih (inside_of_copy i k).2
      exact ⟨hy,⟨.fwd k q⟩⟩
    · exact False.elim ((outside_of_copy o k).1 hx)
  | rev e w ih =>
    rcases e with k|k
    · obtain ⟨hy,⟨q⟩⟩ := ih (inside_of_copy i k).1
      exact ⟨hy,⟨.rev k q⟩⟩
    · exact False.elim ((outside_of_copy o k).2 hx)

theorem cut_walk_inside (s t : E→V) (S : Finset V) [DecidableEq V]
    (i : SupportedCounts (insideEdge s t S)) (o : SupportedCounts (outsideEdge s t S))
    {x y : V} (hx : x∈S) (h : CommonHit s t (i.1+o.1) x y) :
    y∈S ∧ CommonHit s t i.1 x y := by
  obtain ⟨w⟩ := h
  exact sum_walk_stays_inside s t S i o
    (w.transport splitCopies (splitCopies_endpoint s) (splitCopies_endpoint t)) hx

theorem cut_inside_walk_include (s t : E→V) (i o : E→ℕ) {x y : V}
    (h : CommonHit s t i x y) : CommonHit s t (i+o) x y := by
  obtain ⟨w⟩ := h
  exact ⟨w.transport includeLeftCopies (fun _=>rfl) (fun _=>rfl)⟩

theorem cut_component_inside_only (s t : E→V) (S : Finset V) [Fintype V] [DecidableEq V]
    (i : SupportedCounts (insideEdge s t S)) (o : SupportedCounts (outsideEdge s t S))
    (g : V) (hg : g∈S) : currentComponent s t (i.1+o.1) g=currentComponent s t i.1 g := by
  ext x
  simp only [mem_currentComponent]
  exact ⟨fun h=>(cut_walk_inside s t S i o hg h).2,cut_inside_walk_include s t i.1 o.1⟩

end SK.RandomCurrent
end
end

/- Upstream SKCurrentGhostFactor.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
open scoped ENNReal
namespace SK.RandomCurrent

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype V] [DecidableEq E] in
theorem masked_source_add_iff (s t : E→V) (S : Finset V)
    (i : SupportedCounts (insideEdge s t S)) (o : SupportedCounts (outsideEdge s t S))
    (A : V→ZMod 2) (hA : ∀ v∈S,A v=0) :
    countSource s t (i.1+o.1)=A ↔ countSource s t i.1=0 ∧ countSource s t o.1=A := by
  rw [countSource_add]
  constructor
  · intro h
    constructor
    · funext v
      by_cases hv : v∈S
      · have hh := congrFun h v
        simpa [countSource_support_outside s t S o v hv,hA v hv] using hh
      · exact countSource_support_inside s t S i v hv
    · funext v
      by_cases hv : v∈S
      · exact (countSource_support_outside s t S o v hv).trans (hA v hv).symm
      · have hh := congrFun h v
        simpa [countSource_support_inside s t S i v hv] using hh
  · rintro ⟨hI,hO⟩
    rw [hI,hO,zero_add]

def insidePairClusterMass (s t : E→V) (L : E→ℝ) (g : V) (S : Finset V) : ℝ≥0∞ :=
  ∑' u : SupportedCounts (insideEdge s t S) × SupportedCounts (insideEdge s t S),
    if countSource s t u.1.1=0 ∧ countSource s t u.2.1=0 ∧
        currentComponent s t (u.1.1+u.2.1) g=S then
      countWeight L u.1.1*countWeight L u.2.1 else 0

def pairSectorSummand (s t : E→V) (L : E→ℝ) (A B : V→ZMod 2) (g : V) (S : Finset V)
    (m n : E→ℕ) : ℝ≥0∞ :=
  if countSource s t m=A ∧ countSource s t n=B ∧ currentComponent s t (m+n) g=S then
    countWeight L m*countWeight L n else 0

omit [Fintype E] [DecidableEq E] in
theorem pair_sector_support (s t : E→V) (g : V) (S : Finset V) (m n : E→ℕ)
    (h : currentComponent s t (m+n) g=S) :
    (∀ e, ¬insideEdge s t S e → ¬outsideEdge s t S e → m e=0) ∧
      (∀ e, ¬insideEdge s t S e → ¬outsideEdge s t S e → n e=0) := by
  have hh (e : E) (hi : ¬insideEdge s t S e) (ho : ¬outsideEdge s t S e) : m e+n e=0 := by
    apply current_component_boundary_zero s t (m+n) g e
    rw [h]
    intro he
    by_cases hs : s e∈S
    · exact hi ⟨hs,he.mp hs⟩
    · exact ho ⟨hs,fun ht=>hs (he.mpr ht)⟩
  exact ⟨fun e hi ho=>by have he := hh e hi ho; omega,
    fun e hi ho=>by have he := hh e hi ho; omega⟩

omit [DecidableEq E] in
/-- An exact ghost component event can be restricted to the
    physical zero-crossing counts without changing its weight. -/
theorem pair_atComponent_supported (s t : E→V) (L : E→ℝ) (A B : V→ZMod 2)
    (g : V) (S : Finset V) :
    pairCountMass s t L A B (fun m=>currentComponent s t m g=S) =
      ∑' z : CleanCutCounts (insideEdge s t S) (outsideEdge s t S) ×
        CleanCutCounts (insideEdge s t S) (outsideEdge s t S),
        pairSectorSummand s t L A B g S z.1.1 z.2.1 := by
  let C : Set (E→ℕ) := {m | ∀ e,¬insideEdge s t S e→¬outsideEdge s t S e→m e=0}
  let W := pairSectorSummand s t L A B g S
  have heq : pairCountMass s t L A B (fun m=>currentComponent s t m g=S) =
      ∑' m,∑' n,W m n := by
    unfold pairCountMass W pairSectorSummand
    apply tsum_congr
    intro m
    apply tsum_congr
    intro n
    split <;> simp_all
  rw [heq]
  change (∑' m,∑' n,W m n) = ∑' z : ↥C × ↥C,W z.1.1 z.2.1
  rw [ENNReal.tsum_prod (f:=fun m n : ↥C=>W m.1 n.1)]
  rw [_root_.tsum_subtype C (fun m=>∑' n : ↥C,W m n.1)]
  apply tsum_congr
  intro m
  by_cases hm : m∈C
  · rw [Set.indicator_of_mem hm,_root_.tsum_subtype C (W m)]
    apply tsum_congr
    intro n
    by_cases hn : n∈C
    · rw [Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem hn]
      unfold W pairSectorSummand
      split
      next h => exact False.elim (hn (pair_sector_support s t g S m n h.2.2).2)
      next h => rfl
  · rw [Set.indicator_of_notMem hm]
    exact ENNReal.tsum_eq_zero.2 (fun n=>by
      unfold W pairSectorSummand
      split
      next h => exact False.elim (hm (pair_sector_support s t g S m n h.2.2).1)
      next h => rfl)

omit [DecidableEq E] in
/-- The genuine inside × outside factorization of a fixed ghost
    component event, retaining each physical source charge. -/
theorem pair_atComponent_factor (s t : E→V) (L : E→ℝ) (A B : V→ZMod 2)
    (g : V) (S : Finset V) (hg : g∈S) (hA : ∀ v∈S,A v=0) (hB : ∀ v∈S,B v=0) :
    pairCountMass s t L A B (fun m=>currentComponent s t m g=S) =
      insidePairClusterMass s t L g S *
        (currentPartition s t (couplingMask (outsideEdge s t S) L) A *
          currentPartition s t (couplingMask (outsideEdge s t S) L) B) := by
  let P := insideEdge s t S
  let Q := outsideEdge s t S
  have hPQ (e : E) : ¬(P e∧Q e) := fun h=>h.2.1 h.1.1
  let E1 := countCutEquiv P Q hPQ
  let e := (Equiv.prodCongr E1 E1).trans
    (Equiv.prodProdProdComm (SupportedCounts P) (SupportedCounts Q) (SupportedCounts P) (SupportedCounts Q))
  rw [pair_atComponent_supported,← Equiv.tsum_eq e.symm]
  rw [partition_masked,partition_masked]
  unfold insidePairClusterMass
  let W (o : SupportedCounts Q × SupportedCounts Q) : ℝ≥0∞ :=
    (if countSource s t o.1.1=A then countWeight L o.1.1 else 0) *
      (if countSource s t o.2.1=B then countWeight L o.2.1 else 0)
  let U (i : SupportedCounts P × SupportedCounts P) : ℝ≥0∞ :=
    if countSource s t i.1.1=0 ∧ countSource s t i.2.1=0 ∧
        currentComponent s t (i.1.1+i.2.1) g=S then
      countWeight L i.1.1*countWeight L i.2.1 else 0
  have hW : (∑' o,W o) =
      (∑' o : SupportedCounts Q, if countSource s t o.1=A then countWeight L o.1 else 0) *
        (∑' o : SupportedCounts Q, if countSource s t o.1=B then countWeight L o.1 else 0) := by
    rw [ENNReal.tsum_prod' (f:=W)]
    unfold W
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right]
  have hU : (∑' z : (SupportedCounts P × SupportedCounts P) × (SupportedCounts Q × SupportedCounts Q),
      U z.1*W z.2)=(∑' i,U i)*(∑' o,W o) := by
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right]
  change (∑' z : (SupportedCounts P × SupportedCounts P) × (SupportedCounts Q × SupportedCounts Q),
      pairSectorSummand s t L A B g S (z.1.1.1+z.2.1.1) (z.1.2.1+z.2.2.1)) =
      (∑' i,U i)*_
  rw [← hW,← hU]
  apply tsum_congr
  rintro ⟨i,o⟩
  have hsrc1 := masked_source_add_iff s t S i.1 o.1 A hA
  have hsrc2 := masked_source_add_iff s t S i.2 o.2 B hB
  have hc : currentComponent s t ((i.1.1+o.1.1)+(i.2.1+o.2.1)) g =
      currentComponent s t (i.1.1+i.2.1) g := by
    let u : SupportedCounts P := ⟨i.1.1+i.2.1,fun f hf=>by simp [i.1.2 f hf,i.2.2 f hf]⟩
    let v : SupportedCounts Q := ⟨o.1.1+o.2.1,fun f hf=>by simp [o.1.2 f hf,o.2.2 f hf]⟩
    calc
      _ = currentComponent s t (u.1+v.1) g := by congr 1; dsimp [u,v]; abel
      _ = _ := cut_component_inside_only s t S u v g hg
  have hw (i : SupportedCounts P) (o : SupportedCounts Q) :
      countWeight L (i.1+o.1)=countWeight L i.1*countWeight L o.1 := by
    unfold countWeight
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro f _
    by_cases hp : P f
    · have hq : ¬Q f := fun h=>hPQ f ⟨hp,h⟩
      simp [o.2 f hq,edgeWeight]
    · simp [i.2 f hp,edgeWeight]
  unfold pairSectorSummand U W
  rw [hc,hw,hw]
  simp only [hsrc1,hsrc2]
  let H := countSource s t i.1.1=0 ∧ countSource s t i.2.1=0 ∧
    currentComponent s t (i.1.1+i.2.1) g=S
  let OA := countSource s t o.1.1=A
  let OB := countSource s t o.2.1=B
  have hcond : ((countSource s t i.1.1=0 ∧ OA) ∧
      (countSource s t i.2.1=0 ∧ OB) ∧ currentComponent s t (i.1.1+i.2.1) g=S) ↔
      H ∧ OA ∧ OB := by unfold H; tauto
  change (if (countSource s t i.1.1=0 ∧ OA) ∧
      (countSource s t i.2.1=0 ∧ OB) ∧ currentComponent s t (i.1.1+i.2.1) g=S then
      _ else 0) = (if H then _ else 0)*((if OA then _ else 0)*(if OB then _ else 0))
  simp only [hcond]
  by_cases hiH : H <;> by_cases hoA : OA <;> by_cases hoB : OB <;>
    simp [hiH,hoA,hoB]
  ac_rfl

end SK.RandomCurrent
end
end

/- Upstream SKCurrentMonotonicity.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
open scoped ENNReal
namespace SK.RandomCurrent

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Exact ferromagnetic monotonicity under an arbitrary pointwise
    nonnegative increase of the physical edge couplings. This proof
    applies GKS in every true surplus-current source sector. -/
theorem currentPartition_mono_product (s t : E→V) {L D : E→ℝ}
    (hL : ∀ e,0≤L e) (hD : ∀ e,0≤D e) (A : V→ZMod 2) :
    currentPartition s t L A * currentPartition s t (L+D) 0 ≤
      currentPartition s t L 0 * currentPartition s t (L+D) A := by
  rw [split_upper_residual s t hL hD,split_upper_residual s t hL hD]
  simp_rw [← ENNReal.tsum_mul_left,zero_add]
  apply ENNReal.tsum_le_tsum
  intro r
  rw [mul_left_comm (currentPartition s t L A),mul_left_comm (currentPartition s t L 0)]
  exact mul_le_mul_right (actual_current_GKS s t hL A (countSource s t r)) _

theorem currentMoment_mono_ordered (s t : E→V) {L D : E→ℝ}
    (hL : ∀ e,0≤L e) (hD : ∀ e,0≤D e) (A : V→ZMod 2) :
    currentMoment s t L A ≤ currentMoment s t (L+D) A := by
  have hJ (e : E) : 0≤(L+D) e := add_nonneg (hL e) (hD e)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (currentPartition_ne_top s t hL _)
    (currentPartition_ne_top s t hJ _)) (currentPartition_mono_product s t hL hD A)
  simp only [ENNReal.toReal_mul] at h
  unfold currentMoment
  apply (div_le_div_iff₀ (empty_current_toReal_pos s t hL) (empty_current_toReal_pos s t hJ)).2
  simpa only [mul_comm] using h

theorem currentMoment_mono (s t : E→V) {L J : E→ℝ}
    (hL : ∀ e,0≤L e) (hLJ : ∀ e,L e≤J e) (A : V→ZMod 2) :
    currentMoment s t L A ≤ currentMoment s t J A := by
  have h := currentMoment_mono_ordered s t hL (D:=J-L) (fun e=>sub_nonneg.mpr (hLJ e)) A
  have hh : L+(J-L)=J := by abel
  rwa [hh] at h

/-- Adjoining the absent (zero-coupled) ghost adds exactly no
    correlation to the original unbiased Ising graph. -/
theorem zero_ghost_current_bond (s t : E→V) {J : E→ℝ}
    (hJ : ∀ e,0≤J e) (x y : V) :
    currentMoment (ghostL s) (ghostR t) (ghostCoupling J 0) (pairSource (some x) (some y)) =
      currentMoment s t J (pairSource x y) := by
  rw [← biased_bond_eq_ghost_current s t hJ (h:=0) (fun _=>by simp),
    ← normalized_spin_eq_current s t hJ]
  unfold weightedBiasAvg biasedAction isingSpinSum
  simp [character_pair,character_zero,mul_assoc]

end SK.RandomCurrent
end
end

/- Upstream SKCurrentGhostConditional.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
open scoped ENNReal
namespace SK.RandomCurrent

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def atComponentMass (s t : E→V) (L : E→ℝ) (A B : V→ZMod 2)
    (g : V) (S : Finset V) : ℝ≥0∞ :=
  pairCountMass s t L A B (fun n=>currentComponent s t n g=S)

omit [DecidableEq E] in
theorem component_partition_sum (s t : E→V) (L : E→ℝ) (A B : V→ZMod 2)
    (g : V) (P : Finset V→Prop) :
    pairCountMass s t L A B (fun n=>P (currentComponent s t n g)) =
      ∑ S : Finset V,if P S then atComponentMass s t L A B g S else 0 := by
  let C : ((E→ℕ)×(E→ℕ))→Finset V := fun z=>currentComponent s t (z.1+z.2) g
  let F : ((E→ℕ)×(E→ℕ))→ℝ≥0∞ := fun z=>
    if countSource s t z.1=A ∧ countSource s t z.2=B ∧ P (C z) then
      countWeight L z.1*countWeight L z.2 else 0
  change (∑' m,∑' n,F (m,n)) = _
  rw [← ENNReal.tsum_prod' (f:=F),← ENNReal.tsum_fiberwise F C,tsum_fintype]
  apply sum_congr rfl
  intro S _
  rw [_root_.tsum_subtype]
  let W : ((E→ℕ)×(E→ℕ))→ℝ≥0∞ := fun z=>
    if countSource s t z.1=A ∧ countSource s t z.2=B ∧ C z=S then
      countWeight L z.1*countWeight L z.2 else 0
  have hh : atComponentMass s t L A B g S=∑' z,W z := by
    calc
      _ = ∑' m,∑' n,W (m,n) := by
        unfold atComponentMass pairCountMass W C
        apply tsum_congr
        intro m
        apply tsum_congr
        intro n
        split <;> simp_all
      _ = _ := (ENNReal.tsum_prod' (f:=W)).symm
  rw [hh]
  by_cases hp : P S
  · rw [if_pos hp]
    apply tsum_congr
    intro z
    by_cases hC : C z=S
    · have hm : z∈C ⁻¹' {S} := hC
      rw [Set.indicator_of_mem hm]
      simp [F,W,hC,hp]
    · have hm : z∉C ⁻¹' {S} := hC
      rw [Set.indicator_of_notMem hm]
      simp [W,hC]
  · rw [if_neg hp]
    apply ENNReal.tsum_eq_zero.2
    intro z
    by_cases hC : C z=S
    · have hm : z∈C ⁻¹' {S} := hC
      rw [Set.indicator_of_mem hm]
      simp [F,hC,hp]
    · have hm : z∉C ⁻¹' {S} := hC
      exact Set.indicator_of_notMem hm _

omit [DecidableEq E] in
theorem atComponent_without_root_zero (s t : E→V) (L : E→ℝ) (A B : V→ZMod 2)
    (g : V) (S : Finset V) (hg : g∉S) :
    atComponentMass s t L A B g S=0 := by
  unfold atComponentMass pairCountMass
  refine ENNReal.tsum_eq_zero.2 (fun m=>ENNReal.tsum_eq_zero.2 (fun n=>?_))
  split
  next h => exact False.elim (hg (h.2.2 ▸ root_mem_currentComponent s t (m+n) g))
  next h => rfl

omit [DecidableEq E] in
theorem atComponent_xy_cross_zero (s t : E→V) (L : E→ℝ)
    (x y g : V) (S : Finset V) (hx : x∈S) (hy : y∉S) :
    atComponentMass s t L (pairSource x y) 0 g S = 0 := by
  unfold atComponentMass pairCountMass
  refine ENNReal.tsum_eq_zero.2 (fun m=>ENNReal.tsum_eq_zero.2 (fun n=>?_))
  split
  next h =>
    have ha : countSource s t (m+n)=pairSource x y := by rw [countSource_add,h.1,h.2.1,add_zero]
    obtain ⟨w⟩ := source_pair_connected (CopyS s (m+n)) (CopyS t (m+n)) x y
      ((copy_all_sources s t _).trans ha)
    have hxS : x∈currentComponent s t (m+n) g := h.2.2.symm ▸ hx
    obtain ⟨wx⟩ := (mem_currentComponent s t (m+n) g x).1 hxS
    have hyS := (mem_currentComponent s t (m+n) g y).2 ⟨wx.append w⟩
    exact False.elim (hy (h.2.2 ▸ hyS))
  next h => rfl

theorem normalized_partition_eq (s t : E→V) {L : E→ℝ} (hL : ∀ e,0≤L e)
    (A : V→ZMod 2) :
    currentPartition s t L A =
      currentPartition s t L 0 * ENNReal.ofReal (currentMoment s t L A) := by
  have hN := currentPartition_ne_top s t hL A
  have h0 := currentPartition_ne_top s t hL 0
  have hP := (empty_current_toReal_pos s t hL).ne'
  calc
    _ = ENNReal.ofReal (currentPartition s t L A).toReal := (ENNReal.ofReal_toReal hN).symm
    _ = ENNReal.ofReal ((currentPartition s t L 0).toReal*
          ((currentPartition s t L A).toReal/(currentPartition s t L 0).toReal)) := by
      congr 1
      field_simp
    _ = _ := by rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal h0,currentMoment]

def cutCov (s t : E→V) (L : E→ℝ) (S : Finset V) (x y : V) : ℝ :=
  if x∈S ∨ y∈S then 0 else currentMoment s t (couplingMask (outsideEdge s t S) L) (pairSource x y)

theorem atComponent_sector_cov (s t : E→V) {L : E→ℝ} (hL : ∀ e,0≤L e)
    (x y g : V) (S : Finset V) (hy : y∉S) :
    atComponentMass s t L (pairSource x y) 0 g S =
      atComponentMass s t L 0 0 g S * ENNReal.ofReal (cutCov s t L S x y) := by
  by_cases hg : g∈S
  · by_cases hx : x∈S
    · rw [atComponent_xy_cross_zero s t L x y g S hx hy]
      simp [cutCov,hx]
    · have hA (v : V) (hv : v∈S) : pairSource x y v=0 := by
        have h1 : v≠x := fun hh=>hx (hh ▸ hv)
        have h2 : v≠y := fun hh=>hy (hh ▸ hv)
        simp [pairSource,h1,h2]
      have h0 : ∀ v∈S,(0:V→ZMod 2) v=0 := fun _ _=>rfl
      have hL' (e : E) : 0≤couplingMask (outsideEdge s t S) L e := by
        unfold couplingMask
        split <;> simp [hL]
      unfold atComponentMass
      rw [pair_atComponent_factor s t L _ _ g S hg hA h0,
        pair_atComponent_factor s t L _ _ g S hg h0 h0]
      simp only [cutCov,hx,hy,or_self,if_false]
      conv_lhs => rw [normalized_partition_eq s t hL' (pairSource x y)]
      ac_rfl
  · rw [atComponent_without_root_zero s t L _ _ g S hg,
      atComponent_without_root_zero s t L _ _ g S hg,zero_mul]

end SK.RandomCurrent
end
end

/- Upstream SKCurrentGhostMixture.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
open scoped ENNReal
namespace SK.RandomCurrent

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def componentProb (s t : E→V) (L : E→ℝ) (g : V) (S : Finset V) : ℝ :=
  (atComponentMass s t L 0 0 g S).toReal / (currentPartition s t L 0).toReal^2

theorem atComponent_empty_sum (s t : E→V) {L : E→ℝ} (hL : ∀ e,0≤L e) (g : V) :
    (∑ S : Finset V,atComponentMass s t L 0 0 g S) = currentPartition s t L 0^2 := by
  rw [pow_two,total_empty_mass_raw_pair s t hL,
    component_partition_sum s t L 0 0 g (fun _=>True)]
  simp

theorem atComponent_empty_ne_top (s t : E→V) {L : E→ℝ} (hL : ∀ e,0≤L e)
    (g : V) (S : Finset V) : atComponentMass s t L 0 0 g S≠⊤ := by
  have h : atComponentMass s t L 0 0 g S≤∑ T : Finset V,atComponentMass s t L 0 0 g T :=
    single_le_sum (f:=atComponentMass s t L 0 0 g) (fun _ _=>bot_le) (mem_univ S)
  rw [atComponent_empty_sum s t hL,pow_two] at h
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (currentPartition_ne_top s t hL _)
    (currentPartition_ne_top s t hL _)) h

theorem componentProb_sum (s t : E→V) {L : E→ℝ} (hL : ∀ e,0≤L e) (g : V) :
    (∑ S : Finset V,componentProb s t L g S)=1 := by
  unfold componentProb
  rw [← sum_div,← ENNReal.toReal_sum (fun S _=>atComponent_empty_ne_top s t hL g S),
    atComponent_empty_sum s t hL g,ENNReal.toReal_pow]
  exact div_self (pow_ne_zero _ (empty_current_toReal_pos s t hL).ne')

omit [DecidableEq E] in
theorem componentProb_ge_zero (s t : E→V) (L : E→ℝ) (g : V) (S : Finset V) :
    0≤componentProb s t L g S := by
  unfold componentProb
  positivity

omit [DecidableEq E] in
theorem cutCov_ge_zero (s t : E→V) (L : E→ℝ) (S : Finset V) (x y : V) :
    0≤cutCov s t L S x y := by
  unfold cutCov
  split
  · exact le_rfl
  · unfold currentMoment
    positivity

theorem ghost_cut_weighted_sum (s t : E→V) {L : E→ℝ} (hL : ∀ e,0≤L e) (x y g : V) :
    ghostCutMass s t L x y g = ∑ S : Finset V,
      atComponentMass s t L 0 0 g S * ENNReal.ofReal (cutCov s t L S x y) := by
  rw [ghostCut_mass_raw_pair s t hL,
    component_partition_sum s t L (pairSource x y) 0 g (fun S=>y∉S)]
  apply sum_congr rfl
  intro S _
  by_cases hy : y∈S
  · simp [cutCov,hy]
  · simp [hy,atComponent_sector_cov s t hL x y g S hy]

/-- Exact mixture of outside-domain zero-field correlations under
    the original empty/empty ghost component distribution. -/
theorem ghost_cut_original_mixture (s t : E→V) {L : E→ℝ} (hL : ∀ e,0≤L e) (x y g : V) :
    (ghostCutMass s t L x y g).toReal/(currentPartition s t L 0).toReal^2 =
      ∑ S : Finset V,componentProb s t L g S * cutCov s t L S x y := by
  rw [ghost_cut_weighted_sum s t hL,
    ENNReal.toReal_sum (fun S _=>ENNReal.mul_ne_top
      (atComponent_empty_ne_top s t hL g S) ENNReal.ofReal_ne_top),sum_div]
  apply sum_congr rfl
  intro S _
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (cutCov_ge_zero s t L S x y)]
  unfold componentProb
  ring

theorem actual_biased_connected_mixture (s t : E→V) {J : E→ℝ} {h : V→ℝ}
    (hJ : ∀ e,0≤J e) (hh : ∀ x,0≤h x) (x y : V) :
    biasedConnected s t J h x y =
      ∑ S : Finset (Option V),componentProb (ghostL s) (ghostR t) (ghostCoupling J h) none S *
        cutCov (ghostL s) (ghostR t) (ghostCoupling J h) S (some x) (some y) := by
  have hg (e : E⊕V) : 0≤ghostCoupling J h e := by
    cases e with
    | inl e => exact hJ e
    | inr x => exact hh x
  rw [actual_biased_connected_eq_cut s t hJ hh,ghost_cut_original_mixture _ _ hg]

/-- Same-interaction original finite connected covariance dominated
    by the genuine zero-field covariance for arbitrary nonnegative
    sitewise fields. This is the reusable input to the signed MGF. -/
theorem actual_biased_cov_dominated (s t : E→V) {J : E→ℝ} {h : V→ℝ}
    (hJ : ∀ e,0≤J e) (hh : ∀ x,0≤h x) (x y : V) :
    biasedConnected s t J h x y ≤ currentMoment s t J (pairSource x y) := by
  let sG := ghostL s
  let tG := ghostR t
  let L := ghostCoupling J h
  let T := ghostCoupling J (0:V→ℝ)
  have hL (e : E⊕V) : 0≤L e := by
    cases e with
    | inl e => exact hJ e
    | inr x => exact hh x
  have hcut (S : Finset (Option V)) (hg : none∈S) :
      cutCov sG tG L S (some x) (some y) ≤ currentMoment s t J (pairSource x y) := by
    unfold cutCov
    split
    next h =>
      unfold currentMoment
      positivity
    next h =>
      rw [← zero_ghost_current_bond s t hJ]
      change currentMoment sG tG (couplingMask (outsideEdge sG tG S) L)
        (pairSource (some x) (some y)) ≤ currentMoment sG tG T (pairSource (some x) (some y))
      apply currentMoment_mono
      · intro e
        unfold couplingMask
        split <;> simp [hL]
      · intro e
        cases e with
        | inl e =>
          change (if outsideEdge sG tG S (Sum.inl e) then J e else 0) ≤ J e
          split <;> simp [hJ]
        | inr v =>
          have h0 : ¬outsideEdge sG tG S (Sum.inr v) := fun hz=>hz.1 hg
          simp [couplingMask,h0,T,ghostCoupling]
  rw [actual_biased_connected_mixture s t hJ hh]
  change (∑ S : Finset (Option V),componentProb sG tG L none S*cutCov sG tG L S (some x) (some y)) ≤ _
  calc
    _ ≤ ∑ S : Finset (Option V),componentProb sG tG L none S * currentMoment s t J (pairSource x y) := by
      apply sum_le_sum
      intro S _
      by_cases hg : none∈S
      · exact mul_le_mul_of_nonneg_left (hcut S hg) (componentProb_ge_zero _ _ _ _ _)
      · have hz : componentProb sG tG L none S=0 := by
          simp [componentProb,atComponent_without_root_zero sG tG L 0 0 none S hg]
        rw [hz,zero_mul,zero_mul]
    _ = _ := by rw [← sum_mul,componentProb_sum sG tG hL,one_mul]

end SK.RandomCurrent
end
end

/- Upstream SKMixedActualPointwise.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
open scoped ENNReal
namespace SK.RandomCurrent

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def edgeTransportMass (s t : E→V) (L D : E→ℝ) (n r : E→ℕ)
    (x y : V) (e : E) (u v : V) : ℝ≥0∞ :=
  if 0<r e then ENNReal.ofReal (D e) *
    (countWeight D (afterPeel r e) * colorMass s t L n
      (pairSource x u) (pairSource v y) (countSource s t (afterPeel r e))) else 0

omit [Fintype V] in
theorem apply_excess_transport (s t : E→V) (L : E→ℝ) {D : E→ℝ}
    (hD : ∀ e,0≤D e) (n r : E→ℕ) (x y : V) (e : E) (u v : V)
    (wp : CommonWalk (CopyS s n) (CopyS t n) x u) (hr : 0<r e)
    (hC : countSource s t r=countSource s t (afterPeel r e)+pairSource u v) :
    countWeight D r * colorMass s t L n 0 (pairSource x y) (countSource s t r) ≤
      edgeTransportMass s t L D n r x y e u v := by
  rw [edgeTransportMass,if_pos hr]
  have hc : colorMass s t L n 0 (pairSource x y) (countSource s t r) =
      colorMass s t L n (pairSource x u) (pairSource v y) (countSource s t (afterPeel r e)) := by
    unfold colorMass
    rw [Nat.card_congr (excessPeelFiber (CopyS s n) (CopyS t n) wp (countSource s t r))]
    rw [show countSource s t r+pairSource u v=countSource s t (afterPeel r e) by
      rw [hC,toggle_twice]]
  rw [← hc,← mul_assoc]
  gcongr
  exact actual_peel_weight hD r e hr

/-- Fixed (common, surplus) actual factorial sector bound. The
    connected part cancels. In the exterior, one actual first
    exit gives one of the two orientations of an original label. -/
theorem actual_sector_first_excess (s t : E→V) (L : E→ℝ) {D : E→ℝ}
    (hD : ∀ e,0≤D e) (n r : E→ℕ) (x y : V) :
    countWeight D r * colorMass s t L n 0 (pairSource x y) (countSource s t r) ≤
      countWeight D r * colorMass s t L n (pairSource x y) 0 (countSource s t r) +
      ∑ e, (edgeTransportMass s t L D n r x y e (s e) (t e) +
        edgeTransportMass s t L D n r x y e (t e) (s e)) := by
  by_cases hP : CommonHit s t n x y
  · obtain ⟨w⟩ := hP
    have h : colorMass s t L n 0 (pairSource x y) (countSource s t r) =
        colorMass s t L n (pairSource x y) 0 (countSource s t r) := by
      unfold colorMass
      rw [fixed_mixed_color_cancellation _ _ w]
    rw [h]
    exact le_add_of_nonneg_right bot_le
  · let S := {f : Copies n→ZMod 2 // sources (CopyS s n) (CopyS t n) f=0 ∧
      sources (CopyS s n) (CopyS t n) (blueColor f)+countSource s t r=pairSource x y}
    by_cases hF : Nonempty S
    · obtain ⟨f⟩ := hF
      have hcount : countSource s t (n+r)=pairSource x y := by
        simpa only [zero_add] using total_actual_source s t n r 0 (pairSource x y)
          f.1 f.2.1 f.2.2
      obtain ⟨e,he,h⟩ := actual_first_surplus s t n r x y hP hcount
      have hl :
          countWeight D r * colorMass s t L n 0 (pairSource x y) (countSource s t r) ≤
            edgeTransportMass s t L D n r x y e (s e) (t e) +
              edgeTransportMass s t L D n r x y e (t e) (s e) := by
        rcases h with ⟨⟨w⟩,_⟩|⟨⟨w⟩,_⟩
        · exact (apply_excess_transport s t L hD n r x y e (s e) (t e) w he
            (source_afterPeel s t r e he)).trans (le_add_of_nonneg_right bot_le)
        · exact (apply_excess_transport s t L hD n r x y e (t e) (s e) w he
            ((source_afterPeel s t r e he).trans (congrArg _ (pair_swap (s e) (t e))))).trans
              (le_add_of_nonneg_left bot_le)
      have hsingle := single_le_sum
        (f:=fun j : E=>(edgeTransportMass s t L D n r x y j (s j) (t j) +
          edgeTransportMass s t L D n r x y j (t j) (s j)))
        (fun _ _=>bot_le) (mem_univ e)
      exact (hl.trans hsingle).trans (le_add_of_nonneg_left bot_le)
    · let _ : IsEmpty S := not_nonempty_iff.mp hF
      have zero : colorMass s t L n 0 (pairSource x y) (countSource s t r)=0 := by
        unfold colorMass
        change (Nat.card S:ℝ≥0∞)*countWeight L n=0
        rw [Nat.card_of_isEmpty,Nat.cast_zero,zero_mul]
      rw [zero,mul_zero]
      exact bot_le

end SK.RandomCurrent
end
end

/- Upstream SKMixedActualSummed.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
open scoped ENNReal
namespace SK.RandomCurrent

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def positivePeelEquiv (e : E) : {r : E→ℕ // 0<r e} ≃ (E→ℕ) where
  toFun r := afterPeel r.1 e
  invFun r := ⟨r+singleMult e,by
    change 0<r e+singleMult e e
    simp [singleMult]⟩
  left_inv r := Subtype.ext (add_back_peel r.1 e r.2)
  right_inv r := by
    funext i
    exact Nat.add_sub_cancel _ _

omit [Fintype V] in
theorem actual_transport_tsum (s t : E→V) (L D : E→ℝ) (n : E→ℕ)
    (x y : V) (e : E) (u v : V) :
    (∑' r : E→ℕ,edgeTransportMass s t L D n r x y e u v) =
      ENNReal.ofReal (D e) * ∑' r : E→ℕ,countWeight D r *
        colorMass s t L n (pairSource x u) (pairSource v y) (countSource s t r) := by
  let F : (E→ℕ)→ℝ≥0∞ := fun r=>ENNReal.ofReal (D e) * (countWeight D r *
        colorMass s t L n (pairSource x u) (pairSource v y) (countSource s t r))
  let S : Set (E→ℕ) := {r | 0<r e}
  have he (r : E→ℕ) : edgeTransportMass s t L D n r x y e u v =
      Set.indicator S (fun r=>F (afterPeel r e)) r := by
    by_cases hr : 0<r e <;> simp [edgeTransportMass,F,S,hr]
  simp_rw [he]
  rw [← _root_.tsum_subtype]
  change (∑' r : {r : E→ℕ // 0<r e},F (positivePeelEquiv e r)) = _
  rw [Equiv.tsum_eq,← ENNReal.tsum_mul_left]

omit [DecidableEq E] [Fintype V] [DecidableEq V] in
private theorem swap_finite_tsum {X : Type*} (F : X→E→ℝ≥0∞) :
    (∑' x, ∑ e,F x e)=∑ e,∑' x,F x e := by
  calc
    _ = ∑' x,∑' e,F x e := tsum_congr fun x=>(tsum_fintype (fun e=>F x e)).symm
    _ = ∑' e,∑' x,F x e := ENNReal.tsum_comm
    _ = _ := tsum_fintype (fun e => ∑' x,F x e)

private theorem swap_add_tsum_tsum {X Y : Type*} (A B : X→Y→ℝ≥0∞) :
    (∑' x,∑' y,(A x y+B x y)) = (∑' x,∑' y,A x y)+(∑' x,∑' y,B x y) := by
  simp_rw [ENNReal.tsum_add]

omit [DecidableEq E] [Fintype V] [DecidableEq V] in
private theorem swap_fin_tsum_tsum {X Y : Type*} (F : X→Y→E→ℝ≥0∞) :
    (∑' x,∑' y,∑ e,F x y e) = ∑ e,∑' x,∑' y,F x y e := by
  simp_rw [swap_finite_tsum]

theorem summed_edgeTransportMass (s t : E→V) {L D : E→ℝ}
    (hL : ∀ e,0≤L e) (hD : ∀ e,0≤D e) (x y : V) (e : E) (u v : V) :
    (∑' r : E→ℕ,∑' n : E→ℕ,edgeTransportMass s t L D n r x y e u v) =
      ENNReal.ofReal (D e) * (currentPartition s t L (pairSource x u) *
        currentPartition s t (L+D) (pairSource v y)) := by
  rw [ENNReal.tsum_comm]
  simp_rw [actual_transport_tsum]
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_comm,← mixed_source_product s t hL hD]

/-- The exact ordered zero-field positive-current comparison,
    on the actual labeled graph with original normalizers unsuppressed. -/
theorem ordered_actual_current_bound (s t : E→V) {L D : E→ℝ}
    (hL : ∀ e,0≤L e) (hD : ∀ e,0≤D e) (x y : V) :
    currentPartition s t L 0 * currentPartition s t (L+D) (pairSource x y) ≤
      currentPartition s t L (pairSource x y) * currentPartition s t (L+D) 0 +
      ∑ e, (ENNReal.ofReal (D e) *
          (currentPartition s t L (pairSource x (s e)) *
            currentPartition s t (L+D) (pairSource (t e) y)) +
        ENNReal.ofReal (D e) *
          (currentPartition s t L (pairSource x (t e)) *
            currentPartition s t (L+D) (pairSource (s e) y))) := by
  rw [mixed_source_product s t hL hD,mixed_source_product s t hL hD]
  have hb := ENNReal.tsum_le_tsum (fun r : E→ℕ=>ENNReal.tsum_le_tsum (fun n : E→ℕ=>
    actual_sector_first_excess s t L hD n r x y))
  refine hb.trans_eq ?_
  rw [swap_add_tsum_tsum,swap_fin_tsum_tsum]
  apply congrArg _
  apply sum_congr rfl
  intro e _
  rw [swap_add_tsum_tsum,summed_edgeTransportMass s t hL hD,summed_edgeTransportMass s t hL hD]

end SK.RandomCurrent
end
end

/- Upstream SKCurrentOrderedNormalized.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
open scoped ENNReal
namespace SK.RandomCurrent

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def zeroFieldCov (s t : E→V) (L : E→ℝ) (x y : V) : ℝ :=
  currentMoment s t L (pairSource x y)

omit [DecidableEq E] in
theorem zeroFieldCov_nonneg (s t : E→V) (L : E→ℝ) (x y : V) :
    0 ≤ zeroFieldCov s t L x y := by
  unfold zeroFieldCov currentMoment
  positivity

/-- Exact normalization of the original ordered zero-field lattice
    comparison. Each physical edge contributes exactly two orientations. -/
theorem ordered_original_zerofield_comparison (s t : E→V) {L D : E→ℝ}
    (hL : ∀ e,0≤L e) (hD : ∀ e,0≤D e) (x y : V) :
    zeroFieldCov s t (L+D) x y-zeroFieldCov s t L x y ≤
      ∑ e,D e*(zeroFieldCov s t L x (s e)*zeroFieldCov s t (L+D) (t e) y+
        zeroFieldCov s t L x (t e)*zeroFieldCov s t (L+D) (s e) y) := by
  let P := currentPartition s t L
  let Q := currentPartition s t (L+D)
  let W (e : E) :=
    ENNReal.ofReal (D e) * (P (pairSource x (s e)) * Q (pairSource (t e) y)) +
      ENNReal.ofReal (D e) * (P (pairSource x (t e)) * Q (pairSource (s e) y))
  have hJ (e : E) : 0≤(L+D) e := add_nonneg (hL e) (hD e)
  have hP A := currentPartition_ne_top s t hL A
  have hQ A := currentPartition_ne_top s t hJ A
  have hnW (e : E) : W e≠⊤ := ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (hP _) (hQ _)),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (hP _) (hQ _))⟩
  have hs : (∑ e,W e)≠⊤ := ENNReal.sum_ne_top.2 (fun e _=>hnW e)
  have h0 : P 0*Q (pairSource x y) ≤ P (pairSource x y)*Q 0+∑ e,W e :=
    ordered_actual_current_bound s t hL hD x y
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (hP _) (hQ _),hs⟩) h0
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (hP _) (hQ _)) hs,
    ENNReal.toReal_sum (fun e _=>hnW e)] at h
  simp only [ENNReal.toReal_mul] at h
  let a := (P 0).toReal
  let b := (Q 0).toReal
  have ha : 0<a := empty_current_toReal_pos s t hL
  have hb : 0<b := empty_current_toReal_pos s t hJ
  apply (mul_le_mul_iff_left₀ (mul_pos ha hb)).mp
  change ((Q (pairSource x y)).toReal/b-(P (pairSource x y)).toReal/a)*(a*b) ≤
    (∑ e,D e*((P (pairSource x (s e))).toReal/a*((Q (pairSource (t e) y)).toReal/b)+
      (P (pairSource x (t e))).toReal/a*((Q (pairSource (s e) y)).toReal/b)))*(a*b)
  have hl : ((Q (pairSource x y)).toReal/b-(P (pairSource x y)).toReal/a)*(a*b) =
      (P 0).toReal*(Q (pairSource x y)).toReal-(P (pairSource x y)).toReal*(Q 0).toReal := by
    change _ = a*(Q (pairSource x y)).toReal-(P (pairSource x y)).toReal*b
    field_simp
  rw [hl,sum_mul]
  have hterm (e : E) :
      D e*((P (pairSource x (s e))).toReal/a*((Q (pairSource (t e) y)).toReal/b)+
        (P (pairSource x (t e))).toReal/a*((Q (pairSource (s e) y)).toReal/b))*(a*b) =
          (W e).toReal := by
    unfold W
    rw [ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (hP _) (hQ _)))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (hP _) (hQ _)))]
    simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hD e)]
    field_simp
    ring
  simp_rw [hterm]
  linarith only [h]

end SK.RandomCurrent
end
end

/- Upstream SKCurrentUnorderedNormalized.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
namespace SK.RandomCurrent

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem unordered_original_zerofield_comparison (s t : E→V) {L J : E→ℝ}
    (hL : ∀ e,0≤L e) (hJ : ∀ e,0≤J e) (x y : V) :
    zeroFieldCov s t J x y-zeroFieldCov s t L x y ≤
      ∑ e,(max (J e-L e) 0)*(zeroFieldCov s t L x (s e)*zeroFieldCov s t J (t e) y+
        zeroFieldCov s t L x (t e)*zeroFieldCov s t J (s e) y) := by
  let M : E→ℝ := fun e=>min (L e) (J e)
  let D : E→ℝ := fun e=>max (J e-L e) 0
  have hM (e : E) : 0≤M e := le_min (hL e) (hJ e)
  have hD (e : E) : 0≤D e := le_max_right _ _
  have hMD : M+D=J := by
    funext e
    change min (L e) (J e)+max (J e-L e) 0=J e
    rcases le_total (L e) (J e) with h|h
    · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h),add_zero]
  have h := ordered_original_zerofield_comparison s t hM hD x y
  rw [hMD] at h
  have hmono (a b : V) : zeroFieldCov s t M a b≤zeroFieldCov s t L a b :=
    currentMoment_mono s t hM (fun e=>min_le_left _ _) (pairSource a b)
  calc
    _ ≤ zeroFieldCov s t J x y-zeroFieldCov s t M x y := sub_le_sub_left (hmono x y) _
    _ ≤ _ := h
    _ ≤ _ := by
      apply sum_le_sum
      intro e _
      apply mul_le_mul_of_nonneg_left _ (hD e)
      exact add_le_add
        (mul_le_mul_of_nonneg_right (hmono x (s e)) (zeroFieldCov_nonneg s t J (t e) y))
        (mul_le_mul_of_nonneg_right (hmono x (t e)) (zeroFieldCov_nonneg s t J (s e) y))

end SK.RandomCurrent
end
end

/- Upstream SKCurrentPhysicalMixed.lean -/
@[expose] public section
noncomputable section
open Finset BigOperators Classical
namespace SK.RandomCurrent

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem zeroFieldCov_ghost_cut_lower (s t : E→V) {L : E→ℝ} (hL : ∀ e,0≤L e)
    (S : Finset (Option V)) (a b : V) :
    zeroFieldCov (ghostL s) (ghostR t)
      (couplingMask (outsideEdge (ghostL s) (ghostR t) S) (ghostCoupling L 0)) (some a) (some b) ≤
      zeroFieldCov s t L a b := by
  unfold zeroFieldCov
  rw [← zero_ghost_current_bond s t hL]
  apply currentMoment_mono
  · intro e
    unfold couplingMask
    split
    · cases e with
      | inl e => exact hL e
      | inr e => exact le_rfl
    · exact le_rfl
  · intro e
    unfold couplingMask
    split
    · exact le_rfl
    · cases e with
      | inl e => exact hL e
      | inr e => exact le_rfl

/-- Pointwise exact comparison on each possible actual ghost
    complement, with the lower covariance enlarged by GKS. -/
theorem cutCov_mixed_compare (s t : E→V) {L J : E→ℝ} {h : V→ℝ}
    (hL : ∀ e,0≤L e) (hJ : ∀ e,0≤J e) (hh : ∀ a,0≤h a)
    (S : Finset (Option V)) (hg : none∈S) (x y : V) :
    cutCov (ghostL s) (ghostR t) (ghostCoupling J h) S (some x) (some y)-zeroFieldCov s t L x y ≤
      ∑ e,(max (J e-L e) 0)*(zeroFieldCov s t L x (s e)*
        cutCov (ghostL s) (ghostR t) (ghostCoupling J h) S (some (t e)) (some y)+
        zeroFieldCov s t L x (t e)*
        cutCov (ghostL s) (ghostR t) (ghostCoupling J h) S (some (s e)) (some y)) := by
  let sG := ghostL s
  let tG := ghostR t
  let Q := outsideEdge sG tG S
  let Lg := couplingMask Q (ghostCoupling L (0:V→ℝ))
  let Jg := couplingMask Q (ghostCoupling J h)
  let C (a b : V) := cutCov sG tG (ghostCoupling J h) S (some a) (some b)
  have hCC (a b : V) (ha : some a∉S) (hb : some b∉S) :
      C a b=zeroFieldCov sG tG Jg (some a) (some b) := by
    simp [C,cutCov,ha,hb,zeroFieldCov,Jg,Q]
  have hR : ∀ e : E⊕V,0≤Lg e := by
    intro e
    unfold Lg couplingMask
    split
    · cases e with
      | inl e => exact hL e
      | inr e => exact le_rfl
    · exact le_rfl
  have hS : ∀ e : E⊕V,0≤Jg e := by
    intro e
    unfold Jg couplingMask
    split
    · cases e with
      | inl e => exact hJ e
      | inr e => exact hh e
    · exact le_rfl
  have hghost (u : V) : max (Jg (Sum.inr u)-Lg (Sum.inr u)) 0=0 := by
    have h0 : ¬Q (Sum.inr u) := fun hz=>hz.1 hg
    simp [Jg,Lg,couplingMask,h0]
  change C x y-zeroFieldCov s t L x y ≤
    ∑ e,(max (J e-L e) 0)*(zeroFieldCov s t L x (s e)*C (t e) y+zeroFieldCov s t L x (t e)*C (s e) y)
  by_cases hEnds : some x∈S ∨ some y∈S
  · have hxy : C x y=0 := by simp [C,cutCov,hEnds]
    rw [hxy,zero_sub]
    refine (neg_nonpos.mpr (zeroFieldCov_nonneg s t L x y)).trans ?_
    apply sum_nonneg
    intro e _
    exact mul_nonneg (le_max_right _ _) (add_nonneg
      (mul_nonneg (zeroFieldCov_nonneg s t L x (s e)) (cutCov_ge_zero _ _ _ _ _ _))
      (mul_nonneg (zeroFieldCov_nonneg s t L x (t e)) (cutCov_ge_zero _ _ _ _ _ _)))
  · push Not at hEnds
    have hc := unordered_original_zerofield_comparison sG tG hR hS (some x) (some y)
    rw [Fintype.sum_sum_type] at hc
    simp_rw [hghost,zero_mul,sum_const_zero,add_zero] at hc
    calc
      _ ≤ zeroFieldCov sG tG Jg (some x) (some y)-zeroFieldCov sG tG Lg (some x) (some y) := by
        rw [hCC x y hEnds.1 hEnds.2]
        exact sub_le_sub_left (zeroFieldCov_ghost_cut_lower s t hL S x y) _
      _ ≤ _ := hc
      _ ≤ _ := by
        apply sum_le_sum
        intro e _
        by_cases he : Q (Sum.inl e)
        · have hD : max (Jg (Sum.inl e)-Lg (Sum.inl e)) 0=max (J e-L e) 0 := by
            simp [Jg,Lg,couplingMask,he,ghostCoupling]
          rw [hD]
          have hE : some (s e)∉S ∧ some (t e)∉S := he
          rw [hCC (t e) y hE.2 hEnds.2,hCC (s e) y hE.1 hEnds.2]
          apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
          exact add_le_add
            (mul_le_mul_of_nonneg_right (zeroFieldCov_ghost_cut_lower s t hL S x (s e))
              (zeroFieldCov_nonneg sG tG Jg (some (t e)) (some y)))
            (mul_le_mul_of_nonneg_right (zeroFieldCov_ghost_cut_lower s t hL S x (t e))
              (zeroFieldCov_nonneg sG tG Jg (some (s e)) (some y)))
        · have hD : max (Jg (Sum.inl e)-Lg (Sum.inl e)) 0=0 := by
            simp [Jg,Lg,couplingMask,he]
          rw [hD,zero_mul]
          exact mul_nonneg (le_max_right _ _) (add_nonneg
            (mul_nonneg (zeroFieldCov_nonneg s t L x (s e)) (cutCov_ge_zero _ _ _ _ _ _))
            (mul_nonneg (zeroFieldCov_nonneg s t L x (t e)) (cutCov_ge_zero _ _ _ _ _ _)))

/-- Exact original finite mixed-network current comparison with
    arbitrary nonnegative sitewise bias. A physical edge contributes
    its two endpoint orientations, and no replacement law is used. -/
theorem actual_mixed_ising_current_comparison (s t : E→V) {L J : E→ℝ} {h : V→ℝ}
    (hL : ∀ e,0≤L e) (hJ : ∀ e,0≤J e) (hh : ∀ a,0≤h a) (x y : V) :
    biasedConnected s t J h x y-zeroFieldCov s t L x y ≤
      ∑ e,(max (J e-L e) 0)*(zeroFieldCov s t L x (s e)*biasedConnected s t J h (t e) y+
        zeroFieldCov s t L x (t e)*biasedConnected s t J h (s e) y) := by
  let sG := ghostL s
  let tG := ghostR t
  let Jg := ghostCoupling J h
  let μ (S : Finset (Option V)) := componentProb sG tG Jg none S
  let C (S : Finset (Option V)) (a b : V) := cutCov sG tG Jg S (some a) (some b)
  let G := zeroFieldCov s t L
  let D (e : E) := max (J e-L e) 0
  have hJG (e : E⊕V) : 0≤Jg e := by
    cases e with
    | inl e => exact hJ e
    | inr a => exact hh a
  have hμ : (∑ S : Finset (Option V),μ S)=1 := componentProb_sum sG tG hJG none
  have hc (a b : V) : biasedConnected s t J h a b =
      ∑ S : Finset (Option V),μ S*C S a b := actual_biased_connected_mixture s t hJ hh a b
  simp_rw [hc]
  change (∑ S : Finset (Option V),μ S*C S x y)-G x y ≤
    ∑ e,D e*(G x (s e)*(∑ S : Finset (Option V),μ S*C S (t e) y)+
      G x (t e)*(∑ S : Finset (Option V),μ S*C S (s e) y))
  have hi : (∑ S : Finset (Option V), μ S*C S x y)-G x y =
      ∑ S : Finset (Option V),μ S*(C S x y-G x y) := by
    simp_rw [mul_sub,sum_sub_distrib,← sum_mul,hμ,one_mul]
  rw [hi]
  calc
    _ ≤ ∑ S : Finset (Option V),μ S*(∑ e,D e*(G x (s e)*C S (t e) y+G x (t e)*C S (s e) y)) := by
      apply sum_le_sum
      intro S _
      by_cases h0 : none∈S
      · exact mul_le_mul_of_nonneg_left (cutCov_mixed_compare s t hL hJ hh S h0 x y)
          (componentProb_ge_zero sG tG Jg none S)
      · have hz : μ S=0 := by
          simp [μ,componentProb,atComponent_without_root_zero sG tG Jg 0 0 none S h0]
        rw [hz,zero_mul,zero_mul]
    _ = _ := by
      calc
        _ = ∑ S : Finset (Option V),∑ e,μ S*(D e*(G x (s e)*C S (t e) y+
              G x (t e)*C S (s e) y)) := by simp only [mul_sum]
        _ = ∑ e,∑ S : Finset (Option V),μ S*(D e*(G x (s e)*C S (t e) y+
              G x (t e)*C S (s e) y)) := sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro e _
          calc
            _ = D e*(∑ S : Finset (Option V),
                (G x (s e)*(μ S*C S (t e) y)+G x (t e)*(μ S*C S (s e) y))) := by
              rw [mul_sum]
              apply sum_congr rfl
              intro S _
              ring
            _ = _ := by rw [sum_add_distrib,← mul_sum,← mul_sum]

end SK.RandomCurrent
end
end

/- Upstream SKR102OrderedGraphPlug.lean -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK
open RandomCurrent

/-- The left amplitude route needs only the ordered, unbiased current
comparison. In particular it does not depend on a biased ghost upper. -/
def R102NormalizedOrderedCurrent : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (s r : E → V) (L D : E → ℝ), (∀ e, 0 ≤ L e) → (∀ e, 0 ≤ D e) →
    ∀ x z, currentMoment s r (L+D) (pairSource x z) - currentMoment s r L (pairSource x z) ≤
      ∑ e, D e *
        (currentMoment s r L (pairSource x (s e))*currentMoment s r (L+D) (pairSource (r e) z) +
         currentMoment s r L (pairSource x (r e))*currentMoment s r (L+D) (pairSource (s e) z))

theorem r102_weighted_zero_eq_current {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (s r : E → V) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (x z : V) :
    weightedBiasAvg s r J (fun _=>0) (fun σ => RandomCurrent.sign (σ x)*RandomCurrent.sign (σ z)) =
      currentMoment s r J (pairSource x z) := by
  rw [← normalized_spin_eq_current s r hJ]
  simp only [weightedBiasAvg,biasedAction,isingSpinSum,character_zero,zero_mul,sum_const_zero,
    add_zero,character_pair,one_mul,mul_assoc]
end SK
end
end

/- Upstream SKR102ActualMixedClosed.lean -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK
open RandomCurrent

variable {Γ β h : ℝ} {J L : Kern}

/-- Exact normalized quantum pin graph wired to the real finite
cut-component current proof, for a nonnegative field. The signed
extension below reuses the independently checked pressure helper. -/
theorem r102_actual_mixed_finite (hg : 0 < Γ) (hb : 0 < β) (hh : 0 ≤ h)
    (hJ : ∀ᵐ u ∂clock2, 0 ≤ J u) (hL : ∀ᵐ u ∂clock2, 0 ≤ L u) :
    R102FiniteComparator Γ β h J L := by
  apply r102_comparator_of_graph_bound hg hb hh hJ hL
  intro k u l hs
  dsimp only
  intro x z
  let E := r102BackboneEdges β k u u l
  have hu : u ∈ r102GridPinSet k := r102_sort_grid_mem k (by rw [hs]; exact List.mem_cons_self)
  have hl : ∀ b ∈ l, b ∈ r102GridPinSet k := fun b hm => r102_sort_grid_mem k
    (by rw [hs]; exact List.mem_cons_of_mem u hm)
  have ho : (u::l).Pairwise (· < ·) := by rw [← hs]; exact r102_sorted_grid_strict k
  have hp := r102_backbone_duration_pos hb k hu hu hl ho
  have pl := r102_actual_ising_coupling_nonneg hg hL E hp
  have pj := r102_actual_ising_coupling_nonneg hg hJ E hp
  have q := actual_mixed_ising_current_comparison (r102IsingLeft E) (r102IsingRight E) pl pj
    (r102_actual_ising_bias_nonneg hb.le hh k) x z
  have g (a b : Fin (k+1)) : r102FiniteG Γ L E a b =
      zeroFieldCov (r102IsingLeft E) (r102IsingRight E) (r102IsingCoupling Γ L E) a b :=
    r102_weighted_zero_eq_current (r102IsingLeft E) (r102IsingRight E) pl a b
  have r (a b : Fin (k+1)) : r102FiniteR Γ β h J E a b =
      biasedConnected (r102IsingLeft E) (r102IsingRight E) (r102IsingCoupling Γ J E)
        (r102IsingBias β h k) a b := rfl
  change r102FiniteR Γ β h J E x z-r102FiniteG Γ L E x z ≤ ∑ e : R102BondLabels E,
    max 0 (r102IsingCoupling Γ J E e-r102IsingCoupling Γ L E e) *
      (r102FiniteG Γ L E x (r102IsingLeft E e)*r102FiniteR Γ β h J E (r102IsingRight E e) z+
       r102FiniteG Γ L E x (r102IsingRight E e)*r102FiniteR Γ β h J E (r102IsingLeft E e) z)
  simpa only [← g,← r,max_comm (r102IsingCoupling Γ J E _-r102IsingCoupling Γ L E _) 0] using q

theorem r102_ordinary_mark_nonnegative (β : ℝ) {J : Kern} (hJ : ∀ᵐ u ∂clock2, 0 ≤ J u) :
    ∀ᵐ u ∂clock2, 0 ≤ r102OrdinaryMark β J u := by
  filter_upwards [hJ,Lp.coeFn_smul (β^2/2) J] with u a b
  change r102OrdinaryMark β J u = (β^2/2)*J u at b
  rw [b]
  exact mul_nonneg (by positivity) a

/-- R102 Chapter 6 Eq. (35) on the genuine quantum ring for all fixed
positive β and Γ, symmetric nonnegative L² physical couplings, and any
constant real longitudinal bias. No mesh/current premise remains. -/
theorem r102_actual_ordinary_mixed_comparison (hg : 0 < Γ) (hb : 0 < β) (h : ℝ)
    (hJ : ∀ᵐ u ∂clock2, 0 ≤ J u) (hL : ∀ᵐ u ∂clock2, 0 ≤ L u)
    (hsym : ∀ᵐ u ∂clock2, max 0 (J u-L u) = max 0 (J u.swap-L u.swap))
    {x z : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    r102RingConnected Γ β h (r102OrdinaryMark β J) (x,z) -
      r102RingCov Γ β (r102OrdinaryMark β L) (x,z) ≤
      β^2*∫ u, r102RingCov Γ β (r102OrdinaryMark β L) (x,u.1)*max 0 (J u-L u)*
        r102RingConnected Γ β h (r102OrdinaryMark β J) (u.2,z) ∂clock2 :=
  r102_ordinary_mixed_signed_circle hg hb h J L
    (r102_actual_mixed_finite hg hb (abs_nonneg h) (r102_ordinary_mark_nonnegative β hJ)
      (r102_ordinary_mark_nonnegative β hL)) hsym hx hz

end SK
end
end

/- Upstream SKOrderedTerminalRows.lean -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal Classical

namespace SK
namespace ActualTerminal

variable {P : Type} [MeasurableSpace P]

/-- This is the fixed reference row times the exact excess interaction.
The third factor is supplied by the biased response, not by a covariance
of the averaged residual. -/
def rowTriple (μ : Measure P) (f : P→ℝ) (W U : P×P→ℝ) (y : P) :=
  ∫ z,f z.1*W z*U (z.2,y) ∂μ.prod μ

private theorem tame_partition {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {g : Ω→ℝ} (hg : Tame g) : Integrable g μ := by
  obtain ⟨B,hB⟩ := hg.2
  exact Integrable.of_bound hg.1.aestronglyMeasurable B
    (Eventually.of_forall fun x=>by simpa [Real.norm_eq_abs] using hB x)

private theorem prod_weight_int (μ : Measure P) [IsProbabilityMeasure μ]
    {f : P→ℝ} (hf : Tame f) {W : P×P→ℝ} (hm : Measurable W)
    (hW : Integrable W (μ.prod μ)) : Integrable (fun z=>f z.1*W z) (μ.prod μ) := by
  obtain ⟨B,hB⟩ := hf.2
  have hBn : 0≤B := by
    have : Nonempty P := nonempty_of_isProbabilityMeasure μ
    exact (abs_nonneg _).trans (hB (Classical.choice ‹Nonempty P›))
  refine (hW.abs.const_mul B).mono' ((hf.1.comp measurable_fst).mul hm).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (hB z.1) (abs_nonneg _)

/-- Exact Fubini for the normalized circle row. Stationarity appears
only as row integrals of W and U. W can be unbounded but integrable;
outer covariance rows remain bounded. -/
theorem integrate_rowTriple (μ : Measure P) [IsProbabilityMeasure μ]
    {f : P→ℝ} (hf : Tame f) {W U : P×P→ℝ}
    (hm : Measurable W) (hW : Integrable W (μ.prod μ)) (hU : Tame U)
    {w a : ℝ} (hw : ∀ x,(∫ y,W (x,y) ∂μ)=w) (ha : ∀ x,(∫ y,U (x,y) ∂μ)=a) :
    Integrable (rowTriple μ f W U) μ ∧
      (∫ y,rowTriple μ f W U y ∂μ) = (∫ x,f x ∂μ)*w*a := by
  have i₀ := prod_weight_int μ hf hm hW
  obtain ⟨B,hB⟩ := hU.2
  let g (z : (P×P)×P) := f z.1.1*W z.1*U (z.1.2,z.2)
  have mg : Measurable g :=
    (((hf.1.comp (measurable_fst.comp measurable_fst)).mul (hm.comp measurable_fst)).mul
      (hU.1.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have ig : Integrable g ((μ.prod μ).prod μ) := by
    have idom : Integrable (fun z : (P×P)×P=>|f z.1.1*W z.1| *B) ((μ.prod μ).prod μ) :=
      i₀.abs.mul_prod (integrable_const _)
    refine idom.mono' mg.aestronglyMeasurable ?_
    filter_upwards with z
    change ‖f z.1.1*W z.1*U (z.1.2,z.2)‖≤_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
  refine ⟨ig.integral_prod_right,?_⟩
  unfold rowTriple
  rw [← integral_prod_symm g ig,integral_prod g ig]
  have h1 (z : P×P) : (∫ y,g (z,y) ∂μ)=f z.1*W z*a := by
    change (∫ y,f z.1*W z*U (z.2,y) ∂μ)=_
    rw [integral_const_mul,ha]
  simp_rw [h1,integral_mul_const]
  rw [integral_prod _ i₀]
  have h2 (x : P) : (∫ y,f (x,y).1*W (x,y) ∂μ)=f x*w := by
    change (∫ y,f x*W (x,y) ∂μ)=_
    rw [integral_const_mul,hw]
  simp_rw [h2,integral_mul_const]

private theorem rowTriple_nonneg (μ : Measure P) {f : P→ℝ} {W U : P×P→ℝ}
    (hf : ∀ x,0≤f x) (hw : ∀ z,0≤W z) (hu : ∀ z,0≤U z) (y : P) :
    0≤rowTriple μ f W U y :=
  integral_nonneg (fun _=>mul_nonneg (mul_nonneg (hf _) (hw _)) (hu _))

/-- A single actual biased response row: integrate the pointwise
positive-excess comparison, with no Gibbs law substitution.
The same bound controls the positive part, needed for the residual
after averaging over the selected bias law. -/
theorem ordered_positive_row (μ : Measure P) [IsProbabilityMeasure μ]
    {f : P→ℝ} (hf : Tame f) (hf₀ : ∀ x,0≤f x)
    {W U : P×P→ℝ} (hm : Measurable W) (hW : Integrable W (μ.prod μ))
    (hW₀ : ∀ z,0≤W z) (hU : Tame U) (hU₀ : ∀ z,0≤U z) (x : P)
    {w a κ : ℝ} (hκ : 0≤κ)
    (hw : ∀ x,(∫ y,W (x,y) ∂μ)=w) (ha : ∀ x,(∫ y,U (x,y) ∂μ)=a)
    (hcmp : ∀ᵐ y ∂μ,U (x,y)-f y≤κ*rowTriple μ f W U y) :
    (∫ y,max 0 (U (x,y)-f y) ∂μ)≤κ*((∫ y,f y ∂μ)*w*a) ∧
      a≤(∫ y,f y ∂μ)+κ*((∫ y,f y ∂μ)*w*a) := by
  obtain ⟨i,e⟩ := integrate_rowTriple μ hf hm hW hU hw ha
  have iu : Integrable (fun y=>U (x,y)) μ := tame_partition μ
    ⟨hU.1.comp (measurable_const.prodMk measurable_id),
      hU.2.imp (fun _ h y=>h (x,y))⟩
  have iff : Integrable f μ := tame_partition μ hf
  have ip := (integrable_const (0:ℝ) (μ:=μ)).sup (iu.sub iff)
  have hp : (∫ y,max 0 (U (x,y)-f y) ∂μ)≤∫ y,κ*rowTriple μ f W U y ∂μ := by
    apply integral_mono_ae ip (i.const_mul _)
    filter_upwards [hcmp] with y hy
    exact max_le (mul_nonneg hκ (rowTriple_nonneg μ hf₀ hW₀ hU₀ y)) hy
  rw [integral_const_mul,e] at hp
  have he : a - (∫ y,f y ∂μ)≤∫ y,max 0 (U (x,y)-f y) ∂μ := by
    have hh := integral_mono (iu.sub iff) ip (fun y=>le_max_right 0 _)
    change (∫ y,U (x,y)-f y ∂μ)≤(∫ y,max 0 (U (x,y)-f y) ∂μ) at hh
    rw [integral_sub iu iff,ha] at hh
    exact hh
  exact ⟨hp,by linarith only [he,hp]⟩

end ActualTerminal
end SK
end
end

/- Upstream SKAveragedTerminalRows.lean -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal Classical

namespace SK.ActualTerminal

variable {P A : Type} [MeasurableSpace P] [MeasurableSpace A]

/-- Averaging the ordered mixed-current estimate over the *same*
bias law furnishing the original selected stationary residual gives
the correct first line of R102 (187), with no loss from taking a
maximum before versus after expectation. The second conclusion
is the source's pointwise-in-bias row inequality. -/
theorem averaged_ordered_rows (μ : Measure P) [IsProbabilityMeasure μ]
    (η : Measure A) [IsProbabilityMeasure η]
    {f : P→ℝ} (hf : Tame f) (hf₀ : ∀ x,0≤f x)
    {W : P×P→ℝ} (hm : Measurable W) (hW : Integrable W (μ.prod μ))
    (hW₀ : ∀ z,0≤W z)
    {U : A×(P×P)→ℝ} (hU : Tame U) (hU₀ : ∀ z,0≤U z)
    (x : P) {w κ : ℝ} {a : A→ℝ} {R : P→ℝ} (hκ : 0≤κ)
    (hw : ∀ z,(∫ y,W (z,y) ∂μ)=w)
    (ha : ∀ h z,(∫ y,U (h,(z,y)) ∂μ)=a h)
    (hR : ∀ᵐ y ∂μ,R y=∫ h,U (h,(x,y)) ∂η)
    (hcmp : ∀ h,∀ᵐ y ∂μ,U (h,(x,y))-f y ≤ κ*rowTriple μ f W (fun z=>U (h,z)) y) :
    (∫ y, max 0 (R y-f y) ∂μ) ≤
        κ*((∫ y,f y ∂μ)*w*(∫ y,R y ∂μ)) ∧
      ∀ h, a h≤(∫ y,f y ∂μ)+κ*((∫ y,f y ∂μ)*w*a h) := by
  obtain ⟨B,hB⟩ := hU.2
  obtain ⟨F,hF⟩ := hf.2
  let V (z : A×P) := U (z.1,(x,z.2))
  have mV : Measurable V := hU.1.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have iV : Integrable V (η.prod μ) := Integrable.of_bound mV.aestronglyMeasurable B
    (Eventually.of_forall fun z=>by rw [Real.norm_eq_abs];exact hB _)
  let T (z : A×P) := max 0 (V z - f z.2)
  have mT : Measurable T := measurable_const.max (mV.sub (hf.1.comp measurable_snd))
  have iF : Integrable (fun z : A×P=>f z.2) (η.prod μ) := Integrable.of_bound
    (hf.1.comp measurable_snd).aestronglyMeasurable F (Eventually.of_forall fun z=>by
      rw [Real.norm_eq_abs];exact hF _)
  have iT : Integrable T (η.prod μ) := (integrable_const _).sup (iV.sub iF)
  have eqA : (fun h=>∫ y,V (h,y) ∂μ)=a := by
    funext h
    exact ha h x
  have ia : Integrable a η := eqA ▸ iV.integral_prod_left
  have eqR : (∫ y,R y ∂μ)=∫ h,a h ∂η := by
    calc
      _ = ∫ y,∫ h,V (h,y) ∂η ∂μ := integral_congr_ae hR
      _ = ∫ h,∫ y,V (h,y) ∂μ ∂η := (integral_integral_swap iV).symm
      _ = _ := by rw [eqA]
  have order (h : A) := ordered_positive_row μ hf hf₀ hm hW hW₀
    ⟨hU.1.comp (measurable_const.prodMk measurable_id),B,fun z=>hB (h,z)⟩
    (fun z=>hU₀ (h,z)) x hκ hw (ha h) (hcmp h)
  refine ⟨?_,fun h=>(order h).2⟩
  let G (y : P) := ∫ h,T (h,y) ∂η
  let M (y : P) := max 0 ((∫ h,V (h,y) ∂η)-f y)
  have eM : (fun y=>max 0 (R y-f y)) =ᵐ[μ] M :=
    hR.mono (fun y hy=>by simp [M,V,hy])
  have hM (y : P) : M y≤G y := by
    have i1 : Integrable (fun h=>V (h,y)) η := Integrable.of_bound
      (mV.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
      (Eventually.of_forall fun h=>by rw [Real.norm_eq_abs];exact hB (h,(x,y)))
    have i2 : Integrable (fun h=>T (h,y)) η := by
      change Integrable (fun h=>max 0 (V (h,y)-f y)) η
      exact (integrable_const _).sup (i1.sub (integrable_const (f y)))
    apply max_le
    · exact integral_nonneg (fun h=>le_max_left 0 _)
    · have p := integral_mono (i1.sub (integrable_const (f y))) i2
        (fun h=>show V (h,y)-f y≤T (h,y) from le_max_right 0 _)
      change (∫ h,V (h,y)-f y ∂η)≤G y at p
      simpa [integral_sub i1 (integrable_const (f y)),integral_const,probReal_univ,one_smul] using p
  have hM₀ (y : P) : 0≤M y := le_max_left 0 _
  have iG : Integrable G μ := iT.integral_prod_right
  have iM : Integrable M μ := by
    refine iG.mono' ?_ (Eventually.of_forall fun y=>by rw [Real.norm_of_nonneg (hM₀ y)];exact hM y)
    unfold M
    have hv : Measurable (fun y=>∫ h,V (h,y) ∂η) :=
      (StronglyMeasurable.integral_prod_left (f:=fun h y=>V (h,y)) mV.stronglyMeasurable).measurable
    exact (measurable_const.max (hv.sub hf.1)).aestronglyMeasurable
  rw [integral_congr_ae eM,eqR]
  calc
    _ ≤ ∫ y,G y ∂μ := integral_mono iM iG hM
    _ = ∫ h,∫ y,T (h,y) ∂μ ∂η := (integral_integral_swap iT).symm
    _ ≤ ∫ h,κ*((∫ y,f y ∂μ)*w*a h) ∂η := by
      have ii : Integrable (fun h=>κ*((∫ y,f y ∂μ)*w*a h)) η := (ia.const_mul _).const_mul _
      exact integral_mono iT.integral_prod_left ii (fun h=>(order h).1)
    _ = _ := by simp only [integral_const_mul]

end SK.ActualTerminal
end
end

/- Upstream SKStrictPhysicalRows.lean -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal Classical
namespace SK.ActualTerminal

variable {P : Type} [MeasurableSpace P]

/-- Exact normalization and strict susceptibility from the integrated
R102 mixed-current comparison at an original selected terminal. This
does not assert a physical selected stationary representation: its
actual averaged residual and translated row identities are premises.

β scales ordinary time, l is the quenched amplitude, and b is the
total nonnegative excess annealed-pair/harmonic mark. The arithmetic
also works at neighboring l, without conflating quenched l² with
annealed c. -/
theorem strict_physical_row_from_selected
    (μ : Measure P) [IsProbabilityMeasure μ] (η : Measure ℝ) [IsProbabilityMeasure η]
    {β l : ℝ} (hβ : 0<β) (hl : 0<l)
    {f : P→ℝ} (hf : Tame f) (hf₀ : ∀ x,0≤f x)
    {W : P×P→ℝ} (hm : Measurable W) (hW : Integrable W (μ.prod μ))
    (hW₀ : ∀ z,0≤W z)
    {U : ℝ×(P×P)→ℝ} (hU : Tame U) (hU₀ : ∀ z,0≤U z)
    (x : P) {w b : ℝ} {a : ℝ→ℝ} {R : P→ℝ} (hb₀ : 0≤b)
    (hw : ∀ z,(∫ y,W (z,y) ∂μ)=w)
    (ha : ∀ h z,(∫ y,U (h,(z,y)) ∂μ)=a h)
    (hR : ∀ᵐ y ∂μ,R y=∫ h,U (h,(x,y)) ∂η)
    (hcmp : ∀ h,∀ᵐ y ∂μ,U (h,(x,y))-f y ≤ β^2*rowTriple μ f W (fun z=>U (h,z)) y)
    (hχ : l*(β*(∫ y,f y ∂μ))<1)
    (hbar : l*(β*(∫ y,R y ∂μ))≤1)
    (hbudget : β*w ≤ l^2*(β*(∫ y,max 0 (R y-f y) ∂μ))+b)
    (hsmall : (β*(∫ y,f y ∂μ))*b < (1-l*(β*(∫ y,f y ∂μ)))^2) :
    ∃ L : ℝ,0≤L ∧ l*L<1 ∧ ∀ h,β*a h≤L := by
  let χ := β*(∫ y,f y ∂μ)
  let d := β*(∫ y,max 0 (R y-f y) ∂μ)
  let aR := β*(∫ y,R y ∂μ)
  let u (h : ℝ) := β*a h
  have χ₀ : 0≤χ := mul_nonneg hβ.le (integral_nonneg hf₀)
  have d₀ : 0≤d := mul_nonneg hβ.le (integral_nonneg (fun _=>le_max_left _ _))
  have aR₀ : 0≤aR := mul_nonneg hβ.le (integral_nonneg_of_ae
    (hR.mono fun y hy=>hy ▸ integral_nonneg (fun h=>hU₀ (h,(x,y)))))
  have u₀ (h : ℝ) : 0≤u h := mul_nonneg hβ.le (by
    rw [← ha h x]
    exact integral_nonneg (fun y=>hU₀ (h,(x,y))))
  obtain ⟨hδ,hh⟩ := averaged_ordered_rows μ η hf hf₀ hm hW hW₀ hU hU₀ x (sq_nonneg β)
    hw ha hR hcmp
  have hδ' : d≤χ*aR*(l^2*d+b) := by
    calc
      _ ≤ β*(β^2*((∫ y,f y ∂μ)*w*(∫ y,R y ∂μ))) :=
        mul_le_mul_of_nonneg_left hδ hβ.le
      _ = χ*aR*(β*w) := by unfold χ aR;ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (mul_nonneg χ₀ aR₀)
  have hrow (h : ℝ) : u h≤χ+χ*(l^2*d+b)*u h := by
    calc
      _ ≤ β*((∫ y,f y ∂μ)+β^2*((∫ y,f y ∂μ)*w*a h)) :=
        mul_le_mul_of_nonneg_left (hh h) hβ.le
      _ = χ+χ*(β*w)*u h := by unfold χ u;ring
      _ ≤ _ := add_le_add (le_refl χ) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbudget χ₀) (u₀ h))
  let X := l*χ
  let D := l*d
  let B := b/l
  let E := l*aR
  have hB : 0≤B := div_nonneg hb₀ hl.le
  have hχB : X*B = χ*b := by unfold X B;field_simp
  have eq (a : ℝ) : l*(χ*a*(l^2*d+b)) = X*(l*a)*(D+B) := by
    unfold X D B
    field_simp
  have hp (i : ℝ) : l*u i ≤ X+X*(D+B)*(l*u i) := by
    have p := mul_le_mul_of_nonneg_left (hrow i) hl.le
    rw [mul_add] at p
    have ee : X+X*(D+B)*(l*u i)=l*χ+l*(χ*(l^2*d+b)*u i) := by
      rw [show X=l*χ from rfl,show X*(D+B)*(l*u i)=(X*(l*u i))*(D+B) by ring,← eq]
      ring
    rwa [ee]

  have hD : D≤X*E*(D+B) := by
    rw [show E=l*aR from rfl,← eq]
    exact mul_le_mul_of_nonneg_left hδ' hl.le
  have hsmall' : X*B < (1-X)^2 := by
    rw [hχB]
    exact hsmall
  obtain ⟨L,hL₀,hL,hhL⟩ := ScalarCascade.strict_mixed_response_cap
    (u:=fun i=>l*u i) (mul_nonneg hl.le χ₀) hχ (mul_nonneg hl.le d₀) hB hbar
    hsmall' hD hp
  refine ⟨L/l,div_nonneg hL₀ hl.le,?_,?_⟩
  · rwa [mul_div_cancel₀ _ hl.ne']
  · intro h
    exact (le_div_iff₀ hl).mpr (by simpa [u,mul_comm] using hhL h)

end SK.ActualTerminal
end
end

/- Upstream SKWholeClockCurrent.lean -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal Classical
namespace SK.ActualTerminal

variable {P : Type} [MeasurableSpace P]

def squareTriple (μ : Measure P) (C W U : P×P→ℝ) (z : P×P) :=
  ∫ v,C (z.1,v.1)*W v*U (v.2,z.2) ∂μ.prod μ

/-- Whole-clock Fubini: only the comparison covariance C and the
excess kernel W need constant column masses. The individual
connected biased covariance U need not be stationary at all.
This is strictly weaker than the per-row hypothesis. -/
theorem whole_clock_current_integral (μ : Measure P) [IsProbabilityMeasure μ]
    {C W U : P×P→ℝ} (hC : Tame C) (hWm : Measurable W)
    (hW : Integrable W (μ.prod μ)) (hU : Tame U) {c w : ℝ}
    (hc : ∀ z,(∫ x,C (x,z) ∂μ)=c)
    (hw : ∀ z,(∫ x,W (x,z) ∂μ)=w) :
    Integrable (squareTriple μ C W U) (μ.prod μ) ∧
      (∫ z,squareTriple μ C W U z ∂μ.prod μ) = c*w*(∫ z,U z ∂μ.prod μ) := by
  obtain ⟨A,hA⟩ := hC.2
  obtain ⟨B,hB⟩ := hU.2
  have : Nonempty P := nonempty_of_isProbabilityMeasure μ
  let p := Classical.choice ‹Nonempty P›
  have hA₀ : 0≤A := (abs_nonneg _).trans (hA (p,p))
  have hB₀ : 0≤B := (abs_nonneg _).trans (hB (p,p))
  let Ψ (z : (P×P)×(P×P)) := C (z.1.1,z.2.1)*W z.2*U (z.2.2,z.1.2)
  have mΨ : Measurable Ψ :=
    ((hC.1.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).mul (hWm.comp measurable_snd)).mul
      (hU.1.comp ((measurable_snd.comp measurable_snd).prodMk
        (measurable_snd.comp measurable_fst)))
  have iΨ : Integrable Ψ ((μ.prod μ).prod (μ.prod μ)) := by
    have ig : Integrable (fun z : (P×P)×(P×P)=>A*B*|W z.2|) ((μ.prod μ).prod (μ.prod μ)) :=
      (integrable_const _).mul_prod hW.abs
    refine ig.mono' mΨ.aestronglyMeasurable ?_
    filter_upwards with z
    change ‖C (z.1.1,z.2.1)*W z.2*U (z.2.2,z.1.2)‖≤A*B*|W z.2|
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    have h := (mul_le_mul_of_nonneg_right (hA (z.1.1,z.2.1)) (abs_nonneg (W z.2)))
    have h' := mul_le_mul h (hB (z.2.2,z.1.2)) (abs_nonneg _) (mul_nonneg hA₀ (abs_nonneg _))
    exact h'.trans_eq (by ring)
  let a (t : P) := ∫ y,U (t,y) ∂μ
  have e (v : P×P) : (∫ z,Ψ (z,v) ∂μ.prod μ)=W v*(c*a v.2) := by
    have f (z : P×P) : Ψ (z,v)=W v*(C (z.1,v.1)*U (v.2,z.2)) := by
      unfold Ψ;ring
    simp_rw [f]
    rw [integral_const_mul,integral_prod_mul (fun x=>C (x,v.1)) (fun y=>U (v.2,y)),hc]
  have ma : Measurable a := (StronglyMeasurable.integral_prod_right
    (f:=fun t y=>U (t,y)) hU.1.stronglyMeasurable).measurable
  have ha (z : P) : |a z|≤B := by
    apply (abs_integral_le_integral_abs ..).trans
    have hi : Integrable (fun y=>U (z,y)) μ := Integrable.of_bound
      (hU.1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
      (Eventually.of_forall fun y=>by rw [Real.norm_eq_abs];exact hB (z,y))
    exact (integral_mono hi.abs (integrable_const _) (fun y=>hB (z,y))).trans_eq (by simp)
  have iWa : Integrable (fun v : P×P=>W v*a v.2) (μ.prod μ) := by
    refine (hW.abs.mul_const B).mono' (hWm.mul (ma.comp measurable_snd)).aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (ha v.2) (abs_nonneg _)
  have iU : Integrable U (μ.prod μ) := Integrable.of_bound hU.1.aestronglyMeasurable B
    (Eventually.of_forall fun z=>by rw [Real.norm_eq_abs];exact hB z)
  refine ⟨iΨ.integral_prod_left,?_⟩
  change (∫ z,∫ v,Ψ (z,v) ∂μ.prod μ ∂μ.prod μ)=_
  rw [integral_integral_swap iΨ]
  simp_rw [e,show ∀ v : P×P,W v*(c*a v.2)=c*(W v*a v.2) from fun v=>by ring]
  rw [integral_const_mul,integral_prod_symm _ iWa]
  have h (y : P) : (∫ x,W (x,y)*a y ∂μ)=w*a y := by rw [integral_mul_const,hw]
  simp_rw [h,integral_const_mul]
  rw [integral_prod _ iU,← mul_assoc]

/-- The actual selected terminal slope may be bounded directly
after integrating against the two independent physical clock times.
The final hypothesis is the continuum first-exit comparison. -/
theorem whole_clock_ordered_positive (μ : Measure P) [IsProbabilityMeasure μ]
    {C W U : P×P→ℝ} (hC : Tame C) (hC₀ : ∀ z,0≤C z)
    (hWm : Measurable W) (hW : Integrable W (μ.prod μ)) (hW₀ : ∀ z,0≤W z)
    (hU : Tame U) (hU₀ : ∀ z,0≤U z) {c w κ : ℝ} (hκ : 0≤κ)
    (hc : ∀ z,(∫ x,C (x,z) ∂μ)=c)
    (hw : ∀ z,(∫ x,W (x,z) ∂μ)=w)
    (hcmp : ∀ᵐ z ∂μ.prod μ,U z-C z≤κ*squareTriple μ C W U z) :
    (∫ z,max 0 (U z-C z) ∂μ.prod μ) ≤ κ*(c*w*(∫ z,U z ∂μ.prod μ)) ∧
      (∫ z,U z ∂μ.prod μ)≤c+κ*(c*w*(∫ z,U z ∂μ.prod μ)) := by
  obtain ⟨ic,ec⟩ := whole_clock_current_integral μ hC hWm hW hU hc hw
  obtain ⟨A,hA⟩ := hC.2
  obtain ⟨B,hB⟩ := hU.2
  have iC : Integrable C (μ.prod μ) := Integrable.of_bound hC.1.aestronglyMeasurable A
    (Eventually.of_forall fun z=>by rw [Real.norm_eq_abs];exact hA z)
  have iU : Integrable U (μ.prod μ) := Integrable.of_bound hU.1.aestronglyMeasurable B
    (Eventually.of_forall fun z=>by rw [Real.norm_eq_abs];exact hB z)
  have ip : Integrable (fun z=>max 0 (U z-C z)) (μ.prod μ) :=
    (integrable_const _).sup (iU.sub iC)
  have p : (∫ z,max 0 (U z-C z) ∂μ.prod μ) ≤∫ z,κ*squareTriple μ C W U z ∂μ.prod μ := by
    apply integral_mono_ae ip (ic.const_mul _)
    filter_upwards [hcmp] with z hz
    have q : 0≤squareTriple μ C W U z :=
      integral_nonneg (fun _=>mul_nonneg (mul_nonneg (hC₀ _) (hW₀ _)) (hU₀ _))
    exact max_le (mul_nonneg hκ q) hz
  rw [integral_const_mul,ec] at p
  have eC : (∫ z,C z ∂μ.prod μ)=c := by
    rw [integral_prod_symm _ iC]
    simp_rw [hc]
    simp
  have e : (∫ z,U z ∂μ.prod μ)-c≤∫ z,max 0 (U z-C z) ∂μ.prod μ := by
    have p' := integral_mono (iU.sub iC) ip (fun z=>show U z-C z≤max 0 (U z-C z) from le_max_right 0 _)
    change (∫ z,U z-C z ∂μ.prod μ)≤_ at p'
    rwa [integral_sub iU iC,eC] at p'
  exact ⟨p,by linarith only [e,p]⟩

end SK.ActualTerminal
end
end

/- Upstream SKActualTerminalVariance.lean -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set ProbabilityTheory Micro
open scoped ENNReal Classical
namespace SK.ActualTerminal

/-- Fubini between the actual spin expectation and its two-time
connected covariance. No empirical self Gram or cavity covariance
is substituted for the one-site fluctuation. -/
theorem integrate_connected_variance {P U : Type} [MeasurableSpace P] [MeasurableSpace U]
    (ν : Measure P) [IsProbabilityMeasure ν] (μ : Measure U) [IsProbabilityMeasure μ]
    {σ : P×U→ℝ} (hm : Measurable σ) (hσ : ∀ z,|σ z|≤1) :
    (∫ z : U×U, (∫ p,σ (p,z.1)*σ (p,z.2) ∂ν) -
      (∫ p,σ (p,z.1) ∂ν)*(∫ p,σ (p,z.2) ∂ν) ∂μ.prod μ) =
        (∫ p,(∫ u,σ (p,u) ∂μ)^2 ∂ν) -
          (∫ p,∫ u,σ (p,u) ∂μ ∂ν)^2 := by
  let a (u : U) := ∫ p,σ (p,u) ∂ν
  let S (z : P×(U×U)) := σ (z.1,z.2.1)*σ (z.1,z.2.2)
  have iσ : Integrable σ (ν.prod μ) := Integrable.of_bound hm.aestronglyMeasurable 1
    (Eventually.of_forall fun z=>by rw [Real.norm_eq_abs];exact hσ z)
  have hSm : Measurable S :=
    (hm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have iS : Integrable S (ν.prod (μ.prod μ)) := Integrable.of_bound hSm.aestronglyMeasurable 1
    (Eventually.of_forall fun z=>by
      change ‖σ (z.1,z.2.1)*σ (z.1,z.2.2)‖≤1
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hσ _)).trans (hσ _))
  have iA : Integrable a μ := iσ.integral_prod_right
  have kσ : Integrable (Function.uncurry (fun p u=>σ (p,u))) (ν.prod μ) := iσ
  have eA : (∫ u,a u ∂μ)=∫ p,∫ u,σ (p,u) ∂μ ∂ν := (integral_integral_swap kσ).symm
  have eS : (∫ z : U×U,∫ p,S (p,z) ∂ν ∂μ.prod μ) =
       ∫ p,(∫ u,σ (p,u) ∂μ)^2 ∂ν := by
    rw [← integral_integral_swap iS]
    apply integral_congr_ae
    filter_upwards with p
    rw [pow_two,← integral_prod_mul]
  change (∫ z : U×U,(∫ p,S (p,z) ∂ν)-a z.1*a z.2 ∂μ.prod μ)=_
  rw [integral_sub iS.integral_prod_right (iA.mul_prod iA),eS,
    integral_prod_mul,eA,pow_two]

variable {Γ β : ℝ}

theorem actual_terminal_tilt_eq (hb : 0<β) (X : Kern) (q y : ℝ) (p : History 1) :
    r102RingTilt β (y/β) (X-(β^2*q/2) • probeMark hb 0) p =
      y*timeMean β (0:Fin 1) p + localMark β X p -
        (β^2*q)*(timeMean β (0:Fin 1) p)^2/2 := by
  have hi : localMark (n:=1) β (X - (β^2*q/2) • probeMark hb 0) p =
      localMark β X p-(β^2*q/2)*(timeMean β (0:Fin 1) p)^2 := by
    simp only [localMark,Nat.cast_one,one_mul,inner_sub_left,real_inner_smul_left,
      at_one_site_static_probe hb p]
  have hy : y/β*β=y := div_mul_cancel₀ _ hb.ne'
  unfold r102RingTilt r102RingBias
  rw [hi,hy,show (∫ u,r102RingSpin β p u ∂clock)=timeMean β (0:Fin 1) p from rfl]
  ring

/-- The actual selected scalar terminal slope is exactly the
normalized ordinary-circle susceptibility divided by β, prior to
using any row upper bound or top exclusion. -/
theorem actual_terminal_deriv_connected (hg : 0≤Γ) (hb : 0<β) (X : Kern) (q y : ℝ) :
    deriv (printedTerminalMean Γ β X q) y =
      ∫ z,r102RingConnected Γ β (y/β) (X-(β^2*q/2) • probeMark hb 0) z ∂clock2 := by
  have := free_prob hg hb 1
  let J := X-(β^2*q/2) • probeMark hb 0
  let μ := freeLoops 1 Γ β
  let A := localMark (n:=1) β X
  let M := timeMean β (0:Fin 1)
  let h := y/β
  let V := r102RingTilt β h J
  let ν := reweight μ V
  have hV : Tame V := r102_ring_tilt_tame β h J
  have : IsProbabilityMeasure ν := reweight_prob μ hV
  have ef (p : History 1) :
      V p=y*M p+A p-(β^2*q)*(M p)^2/2 := actual_terminal_tilt_eq hb X q y p
  have E (F : History 1→ℝ) : expoE μ V F = ∫ p,F p ∂ν := (reweight_int hV F).symm
  have hEn (k : ℕ) : (∫ p,M p^k ∂ν) =
      ScalarCascade.terminalMoment μ M A (β^2*q) k y /
        ScalarCascade.terminalMass μ M A (β^2*q) y := by
    unfold ν
    rw [reweight_int hV]
    simp_rw [expoZ,ef]
    rfl
  obtain ⟨B,hB⟩ := (local_tilt_tame β X 1).2
  have hD := ScalarCascade.terminal_mean_deriv (μ:=μ)
    (mean_tame β (0:Fin 1)).1 (local_tilt_tame β X 1).1 (mean_abs β (0:Fin 1)) hB (β^2*q) y
  have hm : (∫ p,M p ∂ν)=printedTerminalMean Γ β X q y := by
    convert hEn 1 using 1
    · simp
    · rfl
  have hh : deriv (printedTerminalMean Γ β X q) y =
      (∫ p,M p^2 ∂ν)-(∫ p,M p ∂ν)^2 := by
    rw [hEn 2,hm]
    exact hD.deriv
  have hcov (z : ℝ×ℝ) : r102RingConnected Γ β h J z =
      (∫ p,r102RingSpin β p z.1*r102RingSpin β p z.2 ∂ν) -
        (∫ p,r102RingSpin β p z.1 ∂ν)*(∫ p,r102RingSpin β p z.2 ∂ν) := by
    change expoE μ V (fun p=>crossQ β p p z) -
      expoE μ V (fun p=>r102RingSpin β p z.1) * expoE μ V (fun p=>r102RingSpin β p z.2) = _
    simp only [E,crossQ,overlap,Nat.cast_one,div_one,Fin.sum_univ_one,r102RingSpin,spin]
  rw [hh]
  change _ = ∫ z,r102RingConnected Γ β h J z ∂clock2
  simp_rw [hcov]
  symm
  exact integrate_connected_variance ν clock (r102_ring_spin_joint β)
    (fun z=>(abs_spin z.1 0 (β*z.2)).le)

end SK.ActualTerminal
end
end

/- Upstream SKWholeClockSelected.lean -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal Classical
namespace SK.ActualTerminal

section
variable {P : Type} [MeasurableSpace P]

/-- Whole-clock strict bound on the actual scalar susceptibility:
the comparison and positive excess must have constant columns, but
no translated-row equality for the individual biased covariances is
assumed. The selected mean residual is still an actual law input. -/
theorem whole_clock_selected_strict (μ : Measure P) [IsProbabilityMeasure μ]
    (η : Measure ℝ) [IsProbabilityMeasure η] {β : ℝ} (hβ : 0<β)
    {C W : P×P→ℝ} (hC : Tame C) (hC₀ : ∀ z,0≤C z)
    (hWm : Measurable W) (hW : Integrable W (μ.prod μ)) (hW₀ : ∀ z,0≤W z)
    {V : ℝ×(P×P)→ℝ} (hV : Tame V) (hV₀ : ∀ z,0≤V z)
    {c w b : ℝ} {R : P×P→ℝ} (hb₀ : 0≤b)
    (hc : ∀ z,(∫ x,C (x,z) ∂μ)=c) (hw : ∀ z,(∫ x,W (x,z) ∂μ)=w)
    (hR : ∀ᵐ z ∂μ.prod μ,R z=∫ h,V (h,z) ∂η)
    (hcmp : ∀ h,∀ᵐ z ∂μ.prod μ,V (h,z)-C z ≤ β^2*squareTriple μ C W (fun v=>V (h,v)) z)
    (hχ : β*c<1) (hbar : β*(∫ z,R z ∂μ.prod μ)≤1)
    (hbudget : β*w≤β*(∫ z,max 0 (R z-C z) ∂μ.prod μ)+b)
    (hsmall : (β*c)*b<(1-β*c)^2) :
    ∃ L : ℝ,0≤L ∧ L<1 ∧ ∀ h,β*(∫ z,V (h,z) ∂μ.prod μ)≤L := by
  let ν := μ.prod μ
  obtain ⟨A,hA⟩ := hC.2
  obtain ⟨B,hB⟩ := hV.2
  let T (z : ℝ×(P×P)) := max 0 (V z-C z.2)
  have mT : Measurable T := measurable_const.max (hV.1.sub (hC.1.comp measurable_snd))
  have iV : Integrable V (η.prod ν) := Integrable.of_bound hV.1.aestronglyMeasurable B
    (Eventually.of_forall fun z=>by rw [Real.norm_eq_abs];exact hB z)
  have iC : Integrable (fun z : ℝ×(P×P)=>C z.2) (η.prod ν) := Integrable.of_bound
    (hC.1.comp measurable_snd).aestronglyMeasurable A
    (Eventually.of_forall fun z=>by rw [Real.norm_eq_abs];exact hA z.2)
  have iT : Integrable T (η.prod ν) := (integrable_const _).sup (iV.sub iC)
  let a (h : ℝ) := ∫ z,V (h,z) ∂ν
  have iA : Integrable a η := iV.integral_prod_left
  have eqR : (∫ z,R z ∂ν)=∫ h,a h ∂η := by
    calc
      _ = ∫ z,∫ h,V (h,z) ∂η ∂ν := integral_congr_ae hR
      _ = _ := (integral_integral_swap (f:=fun h z=>V (h,z)) iV).symm
  have order (h : ℝ) := whole_clock_ordered_positive μ hC hC₀ hWm hW hW₀
    ⟨hV.1.comp (measurable_const.prodMk measurable_id),B,fun z=>hB (h,z)⟩
    (fun z=>hV₀ (h,z)) (sq_nonneg β) hc hw (hcmp h)
  let G (z : P×P) := ∫ h,T (h,z) ∂η
  let M (z : P×P) := max 0 ((∫ h,V (h,z) ∂η)-C z)
  have eM : (fun z=>max 0 (R z-C z)) =ᵐ[ν] M := hR.mono (fun z hz=>by simp [M,hz])
  have hM (z : P×P) : M z≤G z := by
    have i1 : Integrable (fun h=>V (h,z)) η := Integrable.of_bound
      (hV.1.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
      (Eventually.of_forall fun h=>by rw [Real.norm_eq_abs];exact hB (h,z))
    have i2 : Integrable (fun h=>T (h,z)) η := by
      change Integrable (fun h=>max 0 (V (h,z)-C z)) η
      exact (integrable_const _).sup (i1.sub (integrable_const (C z)))
    apply max_le
    · exact integral_nonneg (fun h=>le_max_left 0 _)
    · have p := integral_mono (i1.sub (integrable_const (C z))) i2
        (fun h=>show V (h,z)-C z≤T (h,z) from le_max_right 0 _)
      change (∫ h,V (h,z)-C z ∂η)≤G z at p
      simpa [integral_sub i1 (integrable_const (C z)),integral_const,probReal_univ,one_smul] using p
  have iG : Integrable G ν := iT.integral_prod_right
  have iM : Integrable M ν := by
    refine iG.mono' ?_ (Eventually.of_forall fun z=>by rw [Real.norm_of_nonneg (le_max_left 0 _)];exact hM z)
    have mv : Measurable (fun z=>∫ h,V (h,z) ∂η) :=
      (StronglyMeasurable.integral_prod_left (f:=fun h z=>V (h,z)) hV.1.stronglyMeasurable).measurable
    exact (measurable_const.max (mv.sub hC.1)).aestronglyMeasurable
  have hd' : (∫ z,max 0 (R z-C z) ∂ν)≤β^2*(c*w*(∫ z,R z ∂ν)) := by
    rw [integral_congr_ae eM,eqR]
    calc
      _ ≤ ∫ z,G z ∂ν := integral_mono iM iG hM
      _ = ∫ h,∫ z,T (h,z) ∂ν ∂η :=
        (integral_integral_swap (f:=fun h z=>T (h,z)) iT).symm
      _ ≤ ∫ h,β^2*(c*w*a h) ∂η :=
        integral_mono iT.integral_prod_left ((iA.const_mul _).const_mul _) (fun h=>(order h).1)
      _ = _ := by simp only [integral_const_mul]
  let χ := β*c
  let d := β*(∫ z,max 0 (R z-C z) ∂ν)
  let u (h : ℝ) := β*a h
  let aR := β*(∫ z,R z ∂ν)
  have χ₀ : 0≤χ := by
    apply mul_nonneg hβ.le
    have := nonempty_of_isProbabilityMeasure μ
    rw [← hc (Classical.choice this)]
    exact integral_nonneg (fun x=>hC₀ _)
  have d₀ : 0≤d := mul_nonneg hβ.le (integral_nonneg fun _=>le_max_left _ _)
  have a₀ : 0≤aR := mul_nonneg hβ.le (integral_nonneg_of_ae
    (hR.mono fun _ e=>e ▸ integral_nonneg (fun _=>hV₀ _)))
  have u₀ (h : ℝ) : 0≤u h := mul_nonneg hβ.le (integral_nonneg (fun z=>hV₀ (h,z)))
  have hd : d≤χ*aR*(d+b) := by
    calc
      _ ≤ β*(β^2*(c*w*(∫ z,R z ∂ν))) := mul_le_mul_of_nonneg_left hd' hβ.le
      _ = χ*aR*(β*w) := by unfold χ aR; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (mul_nonneg χ₀ a₀)
  have hu (h : ℝ) : u h≤χ+χ*(d+b)*u h := by
    calc
      _ ≤ β*(c+β^2*(c*w*a h)) := mul_le_mul_of_nonneg_left (order h).2 hβ.le
      _ = χ+χ*(β*w)*u h := by unfold χ u;ring
      _ ≤ _ := add_le_add (le_refl χ) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbudget χ₀) (u₀ h))
  exact ScalarCascade.strict_mixed_response_cap χ₀ hχ d₀ hb₀ hbar hsmall hd hu

end

/-- Feed the genuinely selected actual terminal into the whole-clock
result. The mark transformation is exact. The stationary-law premise
has narrowed to C and W and the actual selected residual as a bias
average; individual biased U_h are not assumed stationary. -/
theorem actual_terminal_strict_of_whole_clock {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (X : Kern) (q : ℝ) (η : Measure ℝ) [IsProbabilityMeasure η]
    {C W : ℝ×ℝ→ℝ} (hC : Tame C) (hC₀ : ∀ z,0≤C z)
    (hWm : Measurable W) (hW : Integrable W clock2) (hW₀ : ∀ z,0≤W z)
    {V : ℝ×(ℝ×ℝ)→ℝ} (hV : Tame V) (hV₀ : ∀ z,0≤V z)
    {c w b : ℝ} {R : ℝ×ℝ→ℝ} (hb₀ : 0≤b)
    (hc : ∀ z,(∫ x,C (x,z) ∂clock)=c) (hw : ∀ z,(∫ x,W (x,z) ∂clock)=w)
    (hR : ∀ᵐ z ∂clock2,R z=∫ h,V (h,z) ∂η)
    (hActual : ∀ h,∀ᵐ z ∂clock2,V (h,z)=
      r102RingConnected Γ β (h/β) (X-(β^2*q/2) • probeMark hb 0) z)
    (hcmp : ∀ h,∀ᵐ z ∂clock2,V (h,z)-C z ≤ β^2*squareTriple clock C W (fun v=>V (h,v)) z)
    (hχ : β*c<1) (hbar : β*(∫ z,R z ∂clock2)≤1)
    (hbudget : β*w≤β*(∫ z,max 0 (R z-C z) ∂clock2)+b)
    (hsmall : (β*c)*b<(1-β*c)^2) :
    ∃ L : ℝ,0≤L ∧ L<1 ∧ ∀ h,β*deriv (printedTerminalMean Γ β X q) h≤L := by
  obtain ⟨L,hL₀,hL,hm⟩ := whole_clock_selected_strict clock η hb hC hC₀ hWm hW hW₀
    hV hV₀ hb₀ hc hw hR hcmp hχ hbar hbudget hsmall
  refine ⟨L,hL₀,hL,fun h=>?_⟩
  rw [actual_terminal_deriv_connected hg hb X q h,← integral_congr_ae (hActual h)]
  exact hm h

end SK.ActualTerminal
end
end

/- Source module SKRayTerminal -/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Micro WardSpectral
open scoped Topology RealInnerProductSpace
namespace SK

/- SKR102OrderedLeftRecovery.lean -/
section
open intervalIntegral
variable {Γ β χ t : ℝ} {D Y : Kern}

/-- In R102 the physical lag is evaluated at β times the unit-clock
lag. The measure in Kern is the probability product clock. -/
def r102CircleDyad (β : ℝ) (c : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  c (β*(z.1-z.2))

theorem r102_circle_dyad_meas {c : ℝ → ℝ} (h : Measurable c) :
    Measurable (r102CircleDyad β c) :=
  h.comp (measurable_const.mul (measurable_fst.sub measurable_snd))

/-- Ordinary time row mass, with the factor β, on the probability clock. -/
theorem r102_circle_row_mass (_hb : 0 < β) {c : ℝ → ℝ} (h : Function.Periodic c β)
    (s : ℝ) :
    β*(∫ v, r102CircleDyad β c (s,v) ∂clock) = ∫ v in 0..β, c v := by
  calc
    _ = β • (∫ v in (0:ℝ)..1, c (β*s-β*v)) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      simp only [clock,r102CircleDyad,mul_sub,smul_eq_mul]
    _ = ∫ v in (0:ℝ)..β, c (β*s-v) := by
      simpa only [mul_zero,mul_one] using
        (intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1) (fun v => c (β*s-v)) β)
    _ = ∫ v in β*s-β..β*s, c v := by
      simpa only [sub_zero] using
        (intervalIntegral.integral_comp_sub_left (a:=0) (b:=β) c (β*s))
    _ = ∫ v in (0:ℝ)..β, c v := by
      simpa only [sub_add_cancel,zero_add] using h.intervalIntegral_add_eq (β*s-β) 0

theorem r102_circle_col_mass (_hb : 0 < β) {c : ℝ → ℝ} (h : Function.Periodic c β)
    (s : ℝ) :
    β*(∫ v, r102CircleDyad β c (v,s) ∂clock) = ∫ v in 0..β, c v := by
  calc
    _ = β • (∫ v in (0:ℝ)..1, c (β*v-β*s)) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      simp only [clock,r102CircleDyad,mul_sub,smul_eq_mul]
    _ = ∫ v in (0:ℝ)..β, c (v-β*s) := by
      simpa only [mul_zero,mul_one] using
        (intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1) (fun v => c (v-β*s)) β)
    _ = ∫ v in -β*s..β-β*s, c v := by
      simpa only [zero_sub,neg_mul] using
        (intervalIntegral.integral_comp_sub_right (a:=0) (b:=β) c (β*s))
    _ = ∫ v in (0:ℝ)..β, c v := by
      convert h.intervalIntegral_add_eq (-(β*s)) 0 using 2 <;> ring
end

/- SKR102OriginalResidualFields.lean -/
section
variable {Γ β : ℝ}

/-- Work in ordinary time, so the actual static top removal inside the
terminal exponent is the normalized physical field J, not the
uncorrected marked dyad itself. -/
def r102PhysicalMarkedResidualField (hb : 0<β) (K Y : Kern) (q : ℝ) : Kern :=
  (Y-q • probeMark hb 0)+(2/β^2) • K

theorem r102_residual_field_corrected_mark (hb : 0<β) (K Y : Kern) (q : ℝ) :
    r102OrdinaryMark β (r102PhysicalMarkedResidualField hb K Y q) =
      shiftedMark (β^2/4) K Y-(β^2/2) • (q • probeMark hb 0) := by
  have h : (β^2/2)*(2/β^2)=1 := by field_simp [hb.ne']
  have h' : 2*(β^2/4)=β^2/2 := by ring
  simp only [r102OrdinaryMark,r102PhysicalMarkedResidualField,smul_add,smul_sub,smul_smul,h,one_smul,shiftedMark,h']
  abel

/-- Exact original scalar terminal exponent in literal physical-bias units.
The corresponding bias-law map is y ↦ y/β. -/
theorem r102_actual_marked_terminal_exponent_match (hb : 0<β) (K Y : Kern) (q y : ℝ)
    (p : History 1) :
    spinExp β (shiftedMark (β^2/4) K Y) q y p =
      r102RingTilt β (y/β) (r102OrdinaryMark β (r102PhysicalMarkedResidualField hb K Y q)) p := by
  have e : (y/β)*β=y := div_mul_cancel₀ _ hb.ne'
  rw [r102RingTilt,r102_residual_field_corrected_mark,localMark,Nat.cast_one,one_mul,
    inner_sub_left,real_inner_smul_left,real_inner_smul_left,at_one_site_static_probe hb,
    r102RingBias,e,spinExp]
  change y*timeMean β 0 p+inner ℝ (shiftedMark (β^2/4) K Y) (Qblock β p) -
    β^2*q/2*(timeMean β 0 p)^2 =
    inner ℝ (shiftedMark (β^2/4) K Y) (Qblock β p) -
      (β^2/2)*(q*(timeMean β 0 p)^2)+y*timeMean β 0 p
  ring
end

/- SKR102OriginalRightCurrentJoin.lean -/
section
/-- Exact signed original conditional covariance is jointly measurable in
the real bias and both pins. Only the already-normalized Fock/loop path law
and measurability under its fixed finite prior are used. -/
theorem r102_right_actual_connected_joint {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) (K : Kern) :
    Measurable (fun a : ℝ×(ℝ×ℝ) => r102RingConnected Γ β a.1 K a.2) := by
  have := free_prob hg hb 1
  let V (a : (ℝ×(ℝ×ℝ))×History 1) := r102RingTilt β a.1.1 K a.2
  have hm : Measurable (fun p : History 1 => ∫ t,r102RingSpin β p t ∂clock) :=
    (r102_ring_spin_joint β).stronglyMeasurable.integral_prod_right.measurable
  have mV : Measurable V := by
    exact ((local_tilt_tame β K 1).1.comp measurable_snd).add
      ((measurable_fst.fst.mul_const β).mul (hm.comp measurable_snd))
  have aux {f : (ℝ×(ℝ×ℝ))×History 1→ℝ} (mf : Measurable f) :
      Measurable (fun a : ℝ×(ℝ×ℝ) =>
        expoE (freeLoops 1 Γ β) (r102RingTilt β a.1 K) (fun p=>f (a,p))) := by
    unfold expoE expoZ
    exact (mV.exp.mul mf).stronglyMeasurable.integral_prod_right.measurable.div
      mV.exp.stronglyMeasurable.integral_prod_right.measurable
  exact (aux ((cross_joint 1 β).comp (measurable_snd.prodMk measurable_fst.snd))).sub
    ((aux ((r102_ring_spin_joint β).comp (measurable_snd.prodMk measurable_fst.snd.fst))).mul
     (aux ((r102_ring_spin_joint β).comp (measurable_snd.prodMk measurable_fst.snd.snd))))

set_option maxHeartbeats 900000 in
theorem r102_right_actual_connected_bound {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (h : ℝ) (K : Kern) (z : ℝ×ℝ) : |r102RingConnected Γ β h K z|≤2 := by
  have := free_prob hg hb 1
  have v := r102_ring_tilt_tame β h K
  have a : Tame (fun p : History 1 => crossQ β p p z) :=
    ⟨(cross_joint 1 β).comp (measurable_id.prodMk measurable_const),1,fun p => cross_cap β p p z⟩
  have b (s : ℝ) : Tame (fun p : History 1 => r102RingSpin β p s) :=
    ⟨(r102_ring_spin_joint β).comp (measurable_id.prodMk measurable_const),1,
      fun p=> (abs_spin p 0 (β*s)).le⟩
  let A := expoE (freeLoops 1 Γ β) (r102RingTilt β h K) (fun p=>crossQ β p p z)
  let M (s : ℝ) := expoE (freeLoops 1 Γ β) (r102RingTilt β h K) (fun p=>r102RingSpin β p s)
  have ha : |A|≤1 := expo_bound (μ:=freeLoops 1 Γ β) v a (fun p => cross_cap β p p z)
  have hm (s : ℝ) : |M s|≤1 := expo_bound (μ:=freeLoops 1 Γ β) v (b s)
    (fun p => (abs_spin p 0 (β*s)).le)
  change |A-M z.1*M z.2|≤2
  calc
    _ ≤ |A| + |M z.1*M z.2| := by simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le A 0 (M z.1*M z.2)
    _ = |A| + |M z.1| * |M z.2| := by rw [abs_mul]
    _ ≤ _ := (add_le_add ha (mul_le_mul (hm z.1) (hm z.2) (abs_nonneg _) zero_le_one)).trans_eq (by norm_num)
end

/- SKR102ActualMarkedScalarContact.lean -/
section
open ScalarCascade

variable {Γ β : ℝ} {K D : Kern} {α : Measure ↥Band} [IsProbabilityMeasure α]
    {z : ↥Band} {η : ℝ→ProbabilityMeasure ℝ}

/-- Only the static dyad test of a genuine marked contact is needed to
identify the ordinary integrated residual. The proof does not recover
an original directing law or replace the supplied forward law. -/
theorem r102_actual_marked_contact_static_test (hg : 0≤Γ) (hb : 0<β)
    (opt : D∈optimizerSet β (physicalF Γ β) K)
    (p : AdmissibleTop hb D α z)
    (a : actualForward hg hb (shiftedMark (β^2/4) K D) α η)
    (price : continuumPrice Γ β (shiftedMark (β^2/4) K D) α =
      physicalF Γ β (shiftedMark (β^2/4) K D)) :
    (∫ y, testedSite Γ β (shiftedMark (β^2/4) K D) (probeMark hb 0) z.val y
      ∂(η z.val).toMeasure) = inner ℝ (probeMark hb 0) D := by
  let X := shiftedMark (β^2/4) K D
  let J := probeMark hb 0
  let ν := η z.val
  let G := fun t : ℝ => ∫ y, Real.exp
    (terminalLog Γ β (X+t • J) z.val y-terminalLog Γ β X z.val y) ∂ν.toMeasure
  have j := (averaged_direction hg hb X J z.val ν).sub
    ((hasDerivAt_id' 0).mul_const (inner ℝ J D))
  have i : ∀ᵐ y ∂α, 0≤y.val := by
    filter_upwards [Measure.support_mem_ae] with y hy
    exact (p.2.1 y hy).1
  have hOpt : contactValue β (physicalF Γ β) K D = envelope β (physicalF Γ β) K := opt
  have m : IsLocalMin (fun t => G t-t*inner ℝ J D) 0 := by
    apply Eventually.of_forall
    intro t
    have v := contact_plane hg hb (physicalF_exact hg hb) hOpt (X+t • J)
    change physicalF Γ β X-physicalF Γ β (X+t • J) ≤ inner ℝ D (X-(X+t • J)) at v
    rw [show X-(X+t • J)=-(t • J) by abel,inner_neg_right,real_inner_smul_right,
      real_inner_comm J D] at v
    have hh : t*inner ℝ J D ≤ continuumPrice Γ β (X+t • J) α-continuumPrice Γ β X α := by
      rw [show continuumPrice Γ β X α=physicalF Γ β X from price]
      have g := continuum_upper hg hb (X+t • J) i
      linarith only [g,v]
    have l : t*inner ℝ J D+1 ≤ G t :=
      (Real.add_one_le_exp _).trans ((Real.exp_le_exp.mpr hh).trans (reprice_top a p _))
    change G 0-0*inner ℝ J D ≤ G t-t*inner ℝ J D
    have w : G 0=1 := by simp [G]
    linarith only [l,w]
  simpa only [one_mul] using sub_eq_zero.mp (m.hasDerivAt_eq_zero j)

/-- The original, arbitrary linear-mark analogue of the scalar terminal
susceptibility check. Only a genuine scalar pressure contact, admissible
top and the SAME supplied forward law enter. No midpoint or q=0. -/
theorem r102_actual_marked_static_contact_susceptibility (hg : 0≤Γ) (hb : 0<β)
    (opt : D∈optimizerSet β (physicalF Γ β) K)
    (p : AdmissibleTop hb D α z)
    (a : actualForward hg hb (shiftedMark (β^2/4) K D) α η)
    (price : continuumPrice Γ β (shiftedMark (β^2/4) K D) α =
      physicalF Γ β (shiftedMark (β^2/4) K D)) :
    let X := shiftedMark (β^2/4) K D
    let q := z.val
    let dD := inner ℝ (probeMark hb 0) D
    let ν := (η q).toMeasure
    q < dD ∧ β*(dD-q) = (∫ y,β*deriv (printedTerminalMean Γ β X q) y ∂ν) ∧
    β*(dD-q)≤1 ∧ (∫ y,(β*deriv (printedTerminalMean Γ β X q) y)^2 ∂ν)≤1 := by
  intro X q dD ν
  have h := actual_heat_flow a p
  have c := forward_minimizer a p price.le
  have r := (moment_contact hg hb p h c _ (support_top p)).2
  rw [moment_terminal hg hb h ⟨le_rfl,z.property.2⟩] at r
  have j := r102_actual_marked_contact_static_test hg hb opt p a price
  have t : Tame (testedSite Γ β X (probeMark hb 0) q) :=
    ⟨(tested_cont hg hb _ _ _).measurable,_,tested_bound hg hb _ _ _⟩
  let f := deriv (printedTerminalMean Γ β X q)
  have m : (∫ y, f y ∂ν)=dD-q := by
    simp_rw [f,conditional_slope hg hb]
    rw [integral_sub (tame_int t) (tame_int (mean_square_tame hg hb X q)),j,r]
  have v := forward_stability a p price.le
  refine ⟨sub_pos.mp (m ▸ averaged_strict hg hb X q (η q)),?_,?_,?_⟩
  · rw [integral_const_mul,m]
  · apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,one_pow,← m]
    exact (mul_le_mul_of_nonneg_left (sq_integral_le (site_slope_tame hg hb X q) ν)
      (sq_nonneg _)).trans v
  · simp_rw [mul_pow,integral_const_mul]
    exact v

/-- Convert the zero-frequency probability-clock test to the literal
ordinary-time residual mass of the same physical marked profile. -/
theorem r102_marked_literal_clock_mass (hb : 0<β) {H : ℝ→ℝ} (pH : Function.Periodic H β)
    (hD : r102CircleDyad β H =ᵐ[clock2] D) (q : ℝ) :
    (∫ t in 0..β,H t-q)=β*(inner ℝ (probeMark hb 0) D-q) := by
  let R := fun t => H t-q
  have pR : Function.Periodic R β := by intro t; simp only [R,pH t]
  have hQ : r102CircleDyad β R =ᵐ[clock2] (fun v => D v-q) :=
    hD.mono (fun _ h => congrArg (·-q) h)
  have iD := (Lp.memLp D).integrable (by norm_num)
  have iR := (iD.sub (integrable_const q)).congr hQ.symm
  have row (s : ℝ) : (∫ t,r102CircleDyad β R (s,t) ∂clock) =
      (∫ t in 0..β,R t)/β := by
    apply (eq_div_iff hb.ne').2
    simpa only [mul_comm] using r102_circle_row_mass hb pR s
  have g : β*(∫ v,r102CircleDyad β R v ∂clock2) = ∫ t in 0..β,R t := by
    rw [show clock2=clock.prod clock from rfl,integral_prod _ iR]
    simp_rw [row]
    rw [MeasureTheory.integral_const,probReal_univ,one_smul,mul_div_cancel₀ _ hb.ne']
  rw [MeasureTheory.integral_congr_ae hQ,MeasureTheory.integral_sub iD (integrable_const q),
    MeasureTheory.integral_const,probReal_univ,one_smul] at g
  have e : (∫ v,D v ∂clock2)=inner ℝ (probeMark hb 0) D := by
    rw [real_inner_comm,probe_pair hb]
    simp [oscProbe,oscillator,thermal_zero]
  rw [e] at g
  exact g.symm

/-- Literal physical (a_R≤1) for the attached periodic profile of the
actual positive (indeed any linear) marked optimizer. Its scalar minimizing
law is supplied by the same actual marked pressure contact. -/
theorem r102_actual_marked_literal_residual_mass (hg : 0≤Γ) (hb : 0<β)
    {H : ℝ→ℝ} (pH : Function.Periodic H β) (hD : r102CircleDyad β H =ᵐ[clock2] D)
    (opt : D∈optimizerSet β (physicalF Γ β) K)
    (p : AdmissibleTop hb D α z)
    (a : actualForward hg hb (shiftedMark (β^2/4) K D) α η)
    (price : continuumPrice Γ β (shiftedMark (β^2/4) K D) α =
      physicalF Γ β (shiftedMark (β^2/4) K D)) :
    (∫ t in 0..β,H t-z.val) ∈ Ioc (0:ℝ) 1 := by
  have m := r102_marked_literal_clock_mass hb pH hD z.val
  obtain ⟨q,_,hs,_⟩ := r102_actual_marked_static_contact_susceptibility hg hb opt p a price
  rw [m]
  exact ⟨mul_pos hb (sub_pos.mpr q),hs⟩
end

/- SKR102PeriodicTerminalRotation.lean -/
section
private theorem periodic_dyad_cut {β a : ℝ} {F : ℝ→ℝ} (pF : Function.Periodic F β)
    (v : ℝ×ℝ) :
    r102CircleDyad β F (cutAt 1 a v.1,cutAt 1 a v.2)=r102CircleDyad β F v := by
  unfold r102CircleDyad
  by_cases x : v.1≤a <;> by_cases y : v.2≤a <;> simp only [cutAt,x,y,if_true,if_false]
  · congr 1; ring
  · rw [show β*(v.1+(1-a)-(v.2+ -a))=β*(v.1-v.2)+β by ring,pF]
  · rw [show β*(v.1+ -a-(v.2+(1-a)))=β*(v.1-v.2)-β by ring]
    have h := pF (β*(v.1-v.2)-β)
    rw [sub_add_cancel] at h
    exact h.symm
  · congr 1; ring

def periodicPairTerm (β : ℝ) (F : ℝ→ℝ) (z : SingleLoop×(ℝ×ℝ)) :=
  r102CircleDyad β F z.2 * pinWord [β*z.2.1,β*z.2.2] z.1

private theorem periodicPairTerm_tame {β : ℝ} {F : ℝ→ℝ} (tF : Tame F) :
    Tame (periodicPairTerm β F) := by
  have D : Tame (fun z : SingleLoop×(ℝ×ℝ)=>r102CircleDyad β F z.2) :=
    ⟨(r102_circle_dyad_meas tF.1).comp measurable_snd,tF.2.choose,fun _=>tF.2.choose_spec _⟩
  unfold periodicPairTerm
  simp only [pinWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  exact tame_mul D (tame_mul
    (pair_tame (r:=fun z : SingleLoop×(ℝ×ℝ)=>(z.1,z.2.1)) (clock_signal β) (by fun_prop))
    (pair_tame (r:=fun z : SingleLoop×(ℝ×ℝ)=>(z.1,z.2.2)) (clock_signal β) (by fun_prop)))

/-- The same literal original two-pin insertion used for the unmarked
proof, now for any physical periodic lag coefficient. No reference to
selection or a zero-mark GridGood profile is needed. -/
theorem r102_insert_periodic_actual_pair {β a : ℝ} (hb : 0<β)
    (ha : a∈Icc (0:ℝ) 1) {F : ℝ→ℝ} (tF : Tame F) (pF : Function.Periodic F β)
    {ν : Measure SingleLoop} [IsProbabilityMeasure ν] {W : SingleLoop→ℝ}
    (hW : Tame W) (h : cutInvariant ν β (β*a) W) :
    cutInvariant ν β (β*a) (fun p=>W p*(∫ v,periodicPairTerm β F (p,v) ∂clock2)) := by
  apply cut_insert _ ((cut_preserves ha).prod (cut_preserves ha))
    (fun v => [β*v.1,β*v.2]) (r102CircleDyad β F) _
    (periodicPairTerm_tame tF) hW h
  filter_upwards [ae_clock] with v hv
  have b := clock_duration hb hv.1
  have c := clock_duration hb hv.2
  simp only [List.map_cons,List.map_nil,cut_scale hb]
  exact ⟨by simp; exact ⟨b,c⟩,rfl,periodic_dyad_cut pF v⟩

private theorem periodic_exponent_formula {β : ℝ} (hb : 0<β) {J : Kern} {F : ℝ→ℝ}
    (hJ : r102CircleDyad β F =ᵐ[clock2] J) (y : ℝ) (p : History 1) :
    r102RingTilt β (y/β) (r102OrdinaryMark β J) p =
      y*timeMean β 0 p + (β^2/2)*(∫ v,periodicPairTerm β F (p,v) ∂clock2) := by
  rw [r102RingTilt,localMark,Nat.cast_one,one_mul,r102OrdinaryMark,real_inner_smul_left,
    test_repr,r102RingBias,div_mul_cancel₀ _ hb.ne']
  change (β^2/2)*(∫ v,J v*crossQ β p p v ∂clock2)+y*timeMean β 0 p = _
  rw [add_comm]
  congr 2
  apply integral_congr_ae
  filter_upwards [hJ] with v j
  rw [← j]
  have pp : pinWord [β*v.1,β*v.2] p=crossQ β p p v := by
    simp [pinWord,crossQ,overlap,spin]
  exact congrArg (r102CircleDyad β F v * ·) pp.symm

private theorem periodic_exponent_power {Γ β a : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (ha : a∈Icc (0:ℝ) 1) {J : Kern} {F : ℝ→ℝ} (tF : Tame F) (pF : Function.Periodic F β)
    (hJ : r102CircleDyad β F =ᵐ[clock2] J) (y : ℝ) (n : ℕ) :
    let W := r102RingTilt β (y/β) (r102OrdinaryMark β J)
    cutInvariant (freeLoops 1 Γ β) β (β*a) (fun p=>W p ^ n) := by
  intro W
  have := free_prob hg hb 1
  induction n with
  | zero =>
    intro l i
    simp only [pow_zero,one_mul]
    exact free_word_shift hg (clock_duration hb ha) l i
  | succ n ih =>
    let V := fun p=>W p ^ n
    have tV : Tame V := tame_power (r102_ring_tilt_tame β (y/β) (r102OrdinaryMark β J)) n
    have k := cut_linear y (β^2/2) (tame_mul tV (mean_tame ..))
      (tame_mul tV (tame_avg (periodicPairTerm_tame (β:=β) tF) clock2))
      (insert_mean hb ha tV ih) (r102_insert_periodic_actual_pair hb ha tF pF tV ih)
    have e : (fun p=>W p ^ (n+1)) = fun p=>
        y*(V p*timeMean β 0 p)+(β^2/2)*(V p*(∫ v,periodicPairTerm β F (p,v) ∂clock2)) := by
      funext p
      rw [pow_succ]
      change V p * r102RingTilt β (y/β) (r102OrdinaryMark β J) p = _
      rw [periodic_exponent_formula hb hJ]
      ring
    rw [e]
    exact k

/-- Exact finite periodic rotation of the actual conditional terminal
word for any corrected mark admitting its own physical periodic dyad.
There is no appeal to the unmarked selected law. -/
theorem r102_actual_periodic_marked_terminal_word {Γ β a : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {K Y : Kern} {F : ℝ→ℝ} (tF : Tame F) (pF : Function.Periodic F β)
    {q : ℝ} (hJ : r102CircleDyad β F =ᵐ[clock2] r102PhysicalMarkedResidualField hb K Y q)
    (ha : a∈Icc (0:ℝ) β) (y : ℝ) (l : List ℝ) (i : ∀ t∈l,t∈Icc (0:ℝ) β) :
    let μ := conditionalSite Γ β (shiftedMark (β^2/4) K Y) q y
    (∫ p,pinWord l p ∂μ)=∫ p,pinWord (l.map (cutAt β a)) p ∂μ := by
  have := free_prob hg hb 1
  let J := r102PhysicalMarkedResidualField hb K Y q
  have h : a/β∈Icc (0:ℝ) 1 := ⟨div_nonneg ha.1 hb.le,(div_le_one hb).mpr ha.2⟩
  let W := r102RingTilt β (y/β) (r102OrdinaryMark β J)
  have t : Tame W := r102_ring_tilt_tame β (y/β) (r102OrdinaryMark β J)
  have ee : spinExp β (shiftedMark (β^2/4) K Y) q y = W :=
    funext (r102_actual_marked_terminal_exponent_match hb K Y q y)
  dsimp only [conditionalSite]
  rw [ee,reweight_int t,reweight_int t]
  congr 1
  apply (weighted_word_series _ t l).unique
  apply (weighted_word_series _ t (l.map (cutAt β a))).congr_fun
  intro n
  have b := periodic_exponent_power hg hb h tF pF hJ y n l i
  rw [mul_div_cancel₀ _ hb.ne'] at b
  exact congrArg (· / (n.factorial:ℝ)) b

private theorem marked_at_cut {Γ β t : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {K Y : Kern} {F : ℝ→ℝ} (tF : Tame F) (pF : Function.Periodic F β)
    {q : ℝ} (hJ : r102CircleDyad β F =ᵐ[clock2] r102PhysicalMarkedResidualField hb K Y q)
    (y : ℝ) (ht : t∈Icc (0:ℝ) β) :
    let ν := conditionalSite Γ β (shiftedMark (β^2/4) K Y) q y
    (∫ p,spin p 0 0 ∂ν)=∫ p,spin p 0 t ∂ν := by
  have k : β-t∈Icc (0:ℝ) β := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have b := r102_actual_periodic_marked_terminal_word hg hb tF pF hJ k y [0] (by simp [hb.le])
  have r : cutAt β (β-t) 0=t := by rw [cutAt,if_pos k.1]; ring
  simpa only [pinWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,r] using b

/-- The deterministic one-point mean on the actual signed positive-mark
terminal equals its physical time average, in the exact same law. -/
theorem r102_actual_periodic_marked_stationary_mean {Γ β t : ℝ}
    (hg : 0≤Γ) (hb : 0<β) {K Y : Kern} {F : ℝ→ℝ} (tF : Tame F) (pF : Function.Periodic F β)
    {q : ℝ} (hJ : r102CircleDyad β F =ᵐ[clock2] r102PhysicalMarkedResidualField hb K Y q)
    (y : ℝ) (ht : t∈Icc (0:ℝ) β) :
    let X := shiftedMark (β^2/4) K Y
    (∫ p,spin p 0 t ∂conditionalSite Γ β X q y)=printedTerminalMean Γ β X q y := by
  intro X
  let ν := conditionalSite Γ β X q y
  have := conditional_prob hg hb X q y
  have e : Integrable (Function.uncurry fun p : History 1=>fun r : ℝ=>spin p 0 (β*r))
      (ν.prod clock) := tame_int (clock_signal β)
  rw [← conditional_mean hg hb,← marked_at_cut hg hb tF pF hJ y ht]
  unfold timeMean
  rw [integral_integral_swap e]
  have k := integral_congr_ae (μ:=clock) (f:=fun _=>∫ p,spin p 0 0 ∂ν)
    (g:=fun r=>∫ p,spin p 0 (β*r) ∂ν)
    (mem_unit_clock.mono fun r hr=>marked_at_cut hg hb tF pF hJ y (clock_duration hb hr))
  simpa only [integral_const,probReal_univ,one_smul] using k

end

/- SKR102ActualMarkedContactAttachment.lean -/
section
open ScalarCascade

variable {Γ β : ℝ} {K Y : Kern} {α : Measure ↥Band} [IsProbabilityMeasure α]
    {z : ↥Band} {η : ℝ→ProbabilityMeasure ℝ}

/-- At this genuine original marked scalar pressure contact the tested
dyad tangent holds for every Hilbert-clock direction, not just S₀.
There is no selection or perturbation of the actual forward law. -/
theorem r102_actual_marked_contact_diagonal_test (hg : 0≤Γ) (hb : 0<β)
    (opt : Y∈optimizerSet β (physicalF Γ β) K)
    (p : AdmissibleTop hb Y α z)
    (a : actualForward hg hb (shiftedMark (β^2/4) K Y) α η)
    (price : continuumPrice Γ β (shiftedMark (β^2/4) K Y) α =
      physicalF Γ β (shiftedMark (β^2/4) K Y)) (J : Kern) :
    let X := shiftedMark (β^2/4) K Y
    (∫ y,testedSite Γ β X J z.val y ∂(η z.val).toMeasure)=inner ℝ J Y := by
  intro X
  let ν := η z.val
  let G := fun t : ℝ=>∫ y,Real.exp
    (terminalLog Γ β (X+t • J) z.val y-terminalLog Γ β X z.val y) ∂ν.toMeasure
  have j := (averaged_direction hg hb X J z.val ν).sub
    ((hasDerivAt_id' 0).mul_const (inner ℝ J Y))
  have i : ∀ᵐ y ∂α,0≤y.val := by
    filter_upwards [Measure.support_mem_ae] with y hy
    exact (p.2.1 y hy).1
  have hOpt : contactValue β (physicalF Γ β) K Y=envelope β (physicalF Γ β) K := opt
  have m : IsLocalMin (fun t=>G t-t*inner ℝ J Y) 0 := by
    apply Eventually.of_forall
    intro t
    have v := contact_plane hg hb (physicalF_exact hg hb) hOpt (X+t • J)
    change physicalF Γ β X-physicalF Γ β (X+t • J) ≤ inner ℝ Y (X-(X+t • J)) at v
    rw [show X-(X+t • J)=-(t • J) by abel,inner_neg_right,real_inner_smul_right,
      real_inner_comm J Y] at v
    have hh : t*inner ℝ J Y≤continuumPrice Γ β (X+t • J) α-continuumPrice Γ β X α := by
      rw [show continuumPrice Γ β X α=physicalF Γ β X from price]
      have g := continuum_upper hg hb (X+t • J) i
      linarith only [g,v]
    have l : t*inner ℝ J Y+1≤G t :=
      (Real.add_one_le_exp _).trans ((Real.exp_le_exp.mpr hh).trans (reprice_top a p _))
    change G 0-0*inner ℝ J Y≤G t-t*inner ℝ J Y
    have w : G 0=1 := by simp [G]
    linarith only [l,w]
  simpa only [one_mul] using sub_eq_zero.mp (m.hasDerivAt_eq_zero j)

theorem r102_actual_marked_contact_uncentered_dyad (hg : 0≤Γ) (hb : 0<β)
    (opt : Y∈optimizerSet β (physicalF Γ β) K)
    (p : AdmissibleTop hb Y α z)
    (a : actualForward hg hb (shiftedMark (β^2/4) K Y) α η)
    (price : continuumPrice Γ β (shiftedMark (β^2/4) K Y) α =
      physicalF Γ β (shiftedMark (β^2/4) K Y)) :
    let X := shiftedMark (β^2/4) K Y
    averagedDyad Γ β X z.val (η z.val) =ᵐ[clock2] Y := by
  intro X
  have m := averaged_dyad_mem hg hb X z.val (η z.val)
  have eq : Y=m.toLp _ := by
    apply ext_inner_left ℝ
    intro J
    refine Eq.trans ?_ (dyad_fubini hg hb X J _ _).symm
    simp_rw [conditional_pair hg hb]
    exact (r102_actual_marked_contact_diagonal_test hg hb opt p a price J).symm
  exact (m.coeFn_toLp.symm).trans (Lp.ext_iff.mp eq.symm)

private theorem corrected_connected_eq_actual (hg : 0≤Γ) (hb : 0<β) (K Y : Kern)
    (q y : ℝ) (v : ℝ×ℝ) :
    spinConnected (conditionalSite Γ β (shiftedMark (β^2/4) K Y) q y) (β*v.1) (β*v.2) =
      r102RingConnected Γ β (y/β)
        (r102OrdinaryMark β (r102PhysicalMarkedResidualField hb K Y q)) v := by
  have := free_prob hg hb 1
  have ee : (fun p : History 1=>spinExp β (shiftedMark (β^2/4) K Y) q y p) =
      r102RingTilt β (y/β) (r102OrdinaryMark β (r102PhysicalMarkedResidualField hb K Y q)) :=
    funext (r102_actual_marked_terminal_exponent_match hb K Y q y)
  have mm : Tame (spinExp β (shiftedMark (β^2/4) K Y) q y) := spin_bounded ..
  have xx (p : History 1) : spin p 0 (β*v.1)*spin p 0 (β*v.2)=crossQ β p p v := by
    simp [crossQ,overlap,spin]
  unfold spinConnected conditionalSite r102RingConnected
  simp_rw [reweight_int mm]
  simp only [ee,xx,r102RingSpin,expoE]

/-- An arbitrary genuine marked contact with its own periodic effective
field deterministically has the required centered terminal dyad. The
forward law is the supplied η, not a newly constructed selecting law. -/
theorem r102_actual_periodic_marked_contact_terminal_AE (hg : 0≤Γ) (hb : 0<β)
    (opt : Y∈optimizerSet β (physicalF Γ β) K)
    (p : AdmissibleTop hb Y α z)
    (a : actualForward hg hb (shiftedMark (β^2/4) K Y) α η)
    (price : continuumPrice Γ β (shiftedMark (β^2/4) K Y) α =
      physicalF Γ β (shiftedMark (β^2/4) K Y)) {F : ℝ→ℝ}
    (tF : Tame F) (pF : Function.Periodic F β)
    (hJ : r102CircleDyad β F =ᵐ[clock2] r102PhysicalMarkedResidualField hb K Y z.val) :
    (fun v=>∫ y,r102RingConnected Γ β (y/β)
      (r102OrdinaryMark β (r102PhysicalMarkedResidualField hb K Y z.val)) v
      ∂(η z.val).toMeasure) =ᵐ[clock2] fun v=>Y v-z.val := by
  let X := shiftedMark (β^2/4) K Y
  have dy := r102_actual_marked_contact_uncentered_dyad hg hb opt p a price
  have q := minimizing_top hg hb price p a
  filter_upwards [ae_clock,dy] with v hv hvY
  have eq (y : ℝ) : r102RingConnected Γ β (y/β)
      (r102OrdinaryMark β (r102PhysicalMarkedResidualField hb K Y z.val)) v =
      siteDyad Γ β X z.val y v-(printedTerminalMean Γ β X z.val y)^2 := by
    rw [← corrected_connected_eq_actual hg hb K Y z.val y v,spinConnected,
      r102_actual_periodic_marked_stationary_mean hg hb tF pF hJ y (clock_duration hb hv.1),
      r102_actual_periodic_marked_stationary_mean hg hb tF pF hJ y (clock_duration hb hv.2)]
    rw [site_pair_formula]
    simp only [X,pow_two]
  simp_rw [eq]
  have i1 : Integrable (fun y=>siteDyad Γ β X z.val y v) (η z.val).toMeasure :=
    tame_int (tame_col (site_dyad_tame hg hb X z.val) v)
  have i2 : Integrable (fun y=>(printedTerminalMean Γ β X z.val y)^2) (η z.val).toMeasure :=
    tame_int (mean_square_tame hg hb X z.val)
  change z.val=(∫ y,(printedTerminalMean Γ β X z.val y)^2 ∂(η z.val).toMeasure) at q
  rw [integral_sub i1 i2,← q]
  exact congrArg (·-z.val) hvY

end

/- SKR102ActualMarkedRightAECurrent.lean -/
section
open intervalIntegral
open ActualTerminal

private theorem boundedProbInt {T : Type*} [MeasurableSpace T] {μ : Measure T}
    [IsFiniteMeasure μ] {F : T→ℝ} (mF : Measurable F) {M : ℝ} (bF : ∀ t, |F t|≤M) :
    Integrable F μ := (integrable_const M).mono' mF.aestronglyMeasurable
      (Eventually.of_forall fun t=>by simpa only [Real.norm_eq_abs] using bF t)

theorem dyad_tame {β : ℝ} {F : ℝ→ℝ} (tF : Tame F) : Tame (r102CircleDyad β F) :=
  ⟨r102_circle_dyad_meas tF.1,tF.2.choose,fun _=>tF.2.choose_spec _⟩

theorem right_periodic_mass_prod {β : ℝ} (hb : 0<β) {F : ℝ→ℝ} (tF : Tame F)
    (pF : Function.Periodic F β) :
    β*(∫ v,r102CircleDyad β F v ∂clock2)=∫ t in 0..β,F t := by
  rw [integral_prod_symm _ (tame_int (dyad_tame tF)),← MeasureTheory.integral_const_mul]
  simp_rw [r102_circle_col_mass hb pF]
  rw [MeasureTheory.integral_const,probReal_univ,one_smul]

/-- Whole-clock version of the checked original averaged positive current.
Only clock²-a.e. reference and actual terminal matching are required; no
fixed pin or individual biased time-stationarity premise is introduced. -/
theorem r102_original_AE_right_physical_scalar_step {Γ β χ Bmax : ℝ}
    (hg : 0<Γ) (hb : 0<β) (χ0 : 0≤χ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {J L : Kern} {C R B : ℝ→ℝ} (mC : Measurable C) (mR : Measurable R) (mB : Measurable B)
    (pC : Function.Periodic C β) (pR : Function.Periodic R β) (pB : Function.Periodic B β)
    (bC : ∀ t,C t∈Icc (0:ℝ) 1) (bR : ∀ t,R t∈Icc (0:ℝ) 1)
    (bB : ∀ t,B t∈Icc (0:ℝ) Bmax)
    (hj : r102CircleDyad β (fun t=>R t+B t) =ᵐ[clock2] J)
    (hl : r102CircleDyad β C =ᵐ[clock2] L)
    (hs : ∀ᵐ v ∂clock2,max 0 (J v-L v)=max 0 (J v.swap-L v.swap))
    (mass : (∫ t in 0..β,C t)≤χ)
    (base : r102RingCov Γ β (r102OrdinaryMark β L) =ᵐ[clock2] r102CircleDyad β C)
    (attach : (fun v=>∫ h,r102RingConnected Γ β h (r102OrdinaryMark β J) v ∂μ)
      =ᵐ[clock2] r102CircleDyad β R) :
    let d := ∫ t in 0..β,max 0 (R t-C t)
    let aR := ∫ t in 0..β,R t
    let b := ∫ t in 0..β,B t
    d≤χ*aR*(d+b) := by
  intro d aR b
  let E := fun t=>max 0 (R t-C t)
  let P := fun t=>max 0 (R t+B t-C t)
  let A := r102CircleDyad β C
  let W := r102CircleDyad β P
  let U := r102CircleDyad β R
  let F (h : ℝ) (z : ℝ×ℝ) := r102RingConnected Γ β h (r102OrdinaryMark β J) z
  have bm : 0≤Bmax := (bB 0).1.trans (bB 0).2
  have tC : Tame C := ⟨mC,1,fun t=>(abs_of_nonneg (bC t).1).trans_le (bC t).2⟩
  have tR : Tame R := ⟨mR,1,fun t=>(abs_of_nonneg (bR t).1).trans_le (bR t).2⟩
  have tB : Tame B := ⟨mB,Bmax,fun t=>(abs_of_nonneg (bB t).1).trans_le (bB t).2⟩
  have tP : Tame P := ⟨measurable_const.max ((mR.add mB).sub mC),1+Bmax,fun t=>by
    rw [show P t=max 0 (R t+B t-C t) from rfl,abs_of_nonneg (le_max_left _ _)]
    exact max_le (by linarith) (by linarith [(bR t).2,(bB t).2,(bC t).1])⟩
  have tE : Tame E := ⟨measurable_const.max (mR.sub mC),1,fun t=>by
    rw [show E t=max 0 (R t-C t) from rfl,abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by linarith [(bR t).2,(bC t).1])⟩
  have pP : Function.Periodic P β := by intro t; simp only [P,pR t,pB t,pC t]
  have pE : Function.Periodic E β := by intro t; simp only [E,pR t,pC t]
  have mF : Measurable (Function.uncurry F) :=
    r102_right_actual_connected_joint hg.le hb (r102OrdinaryMark β J)
  have posJ : ∀ᵐ v ∂clock2,0≤J v := hj.mono fun v h=>h ▸ add_nonneg (bR _).1 (bB _).1
  have posL : ∀ᵐ v ∂clock2,0≤L v := hl.mono fun v h=>h ▸ (bC _).1
  have rbase := Measure.ae_ae_of_ae_prod base
  have aswap : ∀ᵐ v ∂clock2,(∫ h,F h (v.2,v.1) ∂μ)=U (v.2,v.1) :=
    (Measure.measurePreserving_swap (μ:=clock) (ν:=clock)).quasiMeasurePreserving.ae attach
  have rattach := Measure.ae_ae_of_ae_prod aswap
  have current : ∀ᵐ z ∂clock2,U z-A z≤β^2*squareTriple clock A W U z := by
    filter_upwards [ae_clock,base,attach,Measure.quasiMeasurePreserving_fst.ae rbase,
      Measure.quasiMeasurePreserving_snd.ae rattach] with z hz hBase hAttach hrow hcol
    let G (a : ℝ×(ℝ×ℝ)) := A (z.1,a.2.1)*W a.2*F a.1 (a.2.2,z.2)
    have mG : Measurable G :=
      (((dyad_tame tC).1.comp (measurable_const.prodMk measurable_snd.fst)).mul
        ((dyad_tame tP).1.comp measurable_snd)).mul
        (mF.comp (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_const)))
    have iG : Integrable G (μ.prod clock2) := boundedProbInt mG (M:=(1+Bmax)*2) (fun a=>by
      rw [show G a=A (z.1,a.2.1)*W a.2*F a.1 (a.2.2,z.2) from rfl,abs_mul,abs_mul]
      have c := bC (β*(z.1-a.2.1))
      have cb : |A (z.1,a.2.1)| ≤ 1 := (abs_of_nonneg c.1).trans_le c.2
      let t := β*(a.2.1-a.2.2)
      have pb : |W a.2|≤1+Bmax := by
        change |max 0 (R t+B t-C t)|≤1+Bmax
        rw [abs_of_nonneg (le_max_left _ _)]
        exact max_le (by linarith) (by linarith [(bR t).2,(bB t).2,(bC t).1])
      exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) cb).trans pb)
        (r102_right_actual_connected_bound hg.le hb _ _ _) (abs_nonneg _) (by linarith))
    have iF : Integrable (fun h=>F h z) μ :=
      boundedProbInt (mF.comp (measurable_id.prodMk measurable_const))
        (fun h=>r102_right_actual_connected_bound hg.le hb h (r102OrdinaryMark β J) z)
    have step (h : ℝ) : F h z-A z≤β^2*(∫ v,G (h,v) ∂clock2) := by
      have cmp := r102_actual_ordinary_mixed_comparison hg hb h posJ posL hs hz.1 hz.2
      rw [hBase] at cmp
      have eq :
          (∫ v,r102RingCov Γ β (r102OrdinaryMark β L) (z.1,v.1)*max 0 (J v-L v)*
            r102RingConnected Γ β h (r102OrdinaryMark β J) (v.2,z.2) ∂clock2) =
          ∫ v,G (h,v) ∂clock2 := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hrow,hj,hl] with v base' j' l'
        rw [base',← j',← l']
        rfl
      rwa [eq] at cmp
    have hi := MeasureTheory.integral_mono (iF.sub (integrable_const (A z)))
      (iG.integral_prod_left.const_mul (β^2)) step
    change (∫ h,F h z-A z ∂μ)≤∫ h, β^2*(∫ v,G (h,v) ∂clock2) ∂μ at hi
    rw [MeasureTheory.integral_sub iF (integrable_const _),MeasureTheory.integral_const,
      probReal_univ,one_smul,hAttach,MeasureTheory.integral_const_mul,integral_integral_swap iG] at hi
    have eq : (∫ v,∫ h,G (h,v) ∂μ ∂clock2)=squareTriple clock A W U z := by
      unfold squareTriple
      apply MeasureTheory.integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hcol] with v h
      change (∫ x,(A (z.1,v.1)*W v)*F x (v.2,z.2) ∂μ)=_
      rw [MeasureTheory.integral_const_mul,h]
    rwa [eq] at hi
  let c := (∫ t in 0..β,C t)/β
  let w := (∫ t in 0..β,P t)/β
  have hc (z : ℝ) : (∫ x,A (x,z) ∂clock)=c :=
    (eq_div_iff hb.ne').2 (by simpa only [A,mul_comm] using r102_circle_col_mass hb pC z)
  have hw (z : ℝ) : (∫ x,W (x,z) ∂clock)=w :=
    (eq_div_iff hb.ne').2 (by simpa only [W,mul_comm] using r102_circle_col_mass hb pP z)
  have hsquare := (whole_clock_ordered_positive clock (dyad_tame tC) (fun _=>(bC _).1)
    (dyad_tame tP).1 (tame_int (dyad_tame tP)) (fun _=>le_max_left (0:ℝ) _)
    (dyad_tame tR) (fun _=>(bR _).1) (sq_nonneg β) hc hw current).1
  have hp : (∫ t in 0..β,P t)≤d+b := by
    have iP : Integrable W clock2 := tame_int (dyad_tame tP)
    have iE : Integrable (r102CircleDyad β E) clock2 := tame_int (dyad_tame tE)
    have iB : Integrable (r102CircleDyad β B) clock2 := tame_int (dyad_tame tB)
    have hi := MeasureTheory.integral_mono iP (iE.add iB)
      (fun z=>by
        let s := β*(z.1-z.2)
        change max 0 (R s+B s-C s)≤max 0 (R s-C s)+B s
        exact max_le (add_nonneg (le_max_left _ _) (bB _).1) (by
          linarith only [le_max_right (0:ℝ) (R s-C s)]))
    rw [integral_add' iE iB] at hi
    have hm := mul_le_mul_of_nonneg_left hi hb.le
    rw [mul_add,right_periodic_mass_prod hb tE pE,right_periodic_mass_prod hb tB pB] at hm
    exact (right_periodic_mass_prod hb tP pP).symm.trans_le hm
  have hA : 0≤aR := intervalIntegral.integral_nonneg hb.le (fun t _=>(bR t).1)
  have hP : 0≤∫ t in 0..β,P t := intervalIntegral.integral_nonneg hb.le (fun t _=>le_max_left _ _)
  have hi := mul_le_mul_of_nonneg_left hsquare hb.le
  change β*(∫ v,r102CircleDyad β E v ∂clock2)≤β*(β^2*(c*w*(∫ v,U v ∂clock2))) at hi
  rw [right_periodic_mass_prod hb tE pE,
    show β*(β^2*(c*w*(∫ v,U v ∂clock2))) =
      (β*c)*(β*(∫ v,U v ∂clock2))*(β*w) by ring] at hi
  rw [right_periodic_mass_prod hb tR pR] at hi
  unfold c w at hi
  simp only [mul_div_cancel₀ _ hb.ne'] at hi
  exact (hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right mass hA) hP)).trans
    (mul_le_mul_of_nonneg_left hp (mul_nonneg χ0 hA))
end

-- REPORTS
end SK
end
end

/- Source module SKRayMass -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000
variable {Γ β w u ε δ r c : ℝ} {K D Y : Kern} {n : ℕ} {hb : 0 < β}

/-- A quenched lower bound on the actual probability of a diagonal ball. -/
theorem ray_mass_cut (hg : 0 ≤ Γ) (hb : 0 < β) (g : Sample n)
    (l : Real.exp (-(n*δ)) ≤ bathRatio Γ β K D g)
    (a : Real.exp (-(n*(β^2/4*r^2-δ))) ≤ 1/2) :
    Real.exp (-(n*δ))/2 ≤
      (tiltedPathLaw Γ β K g).real (farBath β r D n)ᶜ := by
  have h := bath_cost hg hb g l _ (far_bath_meas β r D n).compl
  have := corrected_prob hg hb (shiftedMark (β^2/4) K D) g
  rw [measureReal_compl (far_bath_meas β r D n),probReal_univ] at h
  rw [Real.exp_neg,inv_eq_one_div,div_right_comm,div_le_iff₀ (Real.exp_pos _),mul_comm]
  linarith [(bath_diag hg hb g l r).trans a]

theorem ray_mass_one (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) K)
    (hd : 0 < δ) (hr : δ < β^2/4*r^2) :
    ∀ᶠ n in atTop, (disorder n).real (badRatio Γ β δ K D n) ≤
        Real.exp (-(n*(δ^2/(32*β^2)))) ∧
      ∀ g ∉ badRatio Γ β δ K D n, Real.exp (-(n*δ))/2 ≤
        (tiltedPathLaw Γ β K g).real (farBath β r D n)ᶜ := by
  have l := volume_exp_zero (sub_pos.mpr hr) 1
  filter_upwards [contact_rate hg hb d hd,eventually_gt_atTop 0,
    l.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with n e hn f
  refine ⟨e,fun g h => ray_mass_cut hg hb g ?_ ?_⟩
  · rw [ratio_exp hg hb K D hn,Real.exp_le_exp,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (Nat.cast_nonneg n)
  · simpa only [one_mul] using f.le

theorem ray_ball_inside (he : 0 < ε) (d : dist D Y < ε/2) (n : ℕ) :
    (farBath β (ε/2) Y n)ᶜ ⊆ Qblock β ⁻¹' Metric.ball D ε := by
  intro p h
  have l : ‖Y - Qblock β p‖^2 ≤ (ε/2)^2 := le_of_not_gt h
  have k : dist Y (Qblock β p) ≤ ε/2 := by
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (Y-Qblock β p)]
  rw [mem_preimage,Metric.mem_ball,dist_comm]
  exact (dist_triangle D Y (Qblock β p)).trans_lt (by linarith)


/-- One exceptional set works for the entire exposed or unexposed face at K. -/
theorem ray_mass_uniform (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern)
    (he : 0 < ε) (hc : 0 < c) :
    ∃ (a C : ℝ) (B : ∀ n, Set (Sample n)), 0 < a ∧ 0 < C ∧
      ∀ᶠ n in atTop, (disorder n).real (B n) ≤ C * Real.exp (-(n*a)) ∧
        ∀ g ∉ B n, ∀ D ∈ optimizerSet β (physicalF Γ β) K,
          Real.exp (-(n*c)) ≤
            (tiltedPathLaw Γ β K g).real (Qblock β ⁻¹' Metric.ball D ε) := by
  have t : IsCompact (optimizerSet β (physicalF Γ β) K) :=
    contact_compact hg hb (physicalF_exact hg hb) K
  obtain ⟨s,hs,fs,cov⟩ := t.finite_cover_balls (half_pos he)
  let δ := min (c/2) (β^2/4*(ε/2)^2/2)
  have hd : 0 < δ := by unfold δ; positivity
  have le : δ < β^2/4*(ε/2)^2 := (min_le_right _ _).trans_lt (half_lt_self (by positivity))
  have cd : δ < c := (min_le_left _ _).trans_lt (half_lt_self hc)
  have m := (eventually_all_finite fs).mpr fun Y y => ray_mass_one hg hb (hs y) hd le
  refine ⟨δ^2/(32*β^2),fs.toFinset.card+1,fun n => ⋃ Y ∈ fs.toFinset, badRatio Γ β δ K Y n,
    by positivity,by positivity,?_⟩
  filter_upwards [m,(volume_exp_zero (sub_pos.mpr cd) 1).eventually
    (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with n f h
  constructor
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun Y y => (f Y (fs.mem_toFinset.mp y)).1)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,add_mul,one_mul]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  intro g b D d
  obtain ⟨Y,y,j⟩ := mem_iUnion₂.mp (cov d)
  have := tilted_prob hg hb K g
  have a := (f Y y).2 g (fun z => b (mem_iUnion₂.mpr ⟨Y,fs.mem_toFinset.mpr y,z⟩))
  refine le_trans ?_ (a.trans (measureReal_mono
    (ray_ball_inside he (Metric.mem_ball.mp j) n) (measure_ne_top _ _)))
  rw [show -((n:ℝ)*c) = -(n*(c-δ)) + -(n*δ) by ring,Real.exp_add]
  rw [one_mul] at h
  nlinarith [Real.exp_pos (-(n*δ))]

-- REPORTS
end SK
end
end

/- Source module SKRaySupport -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000
variable {Γ β w u ε δ r c : ℝ} {K D Y : Kern} {n : ℕ} {hb : 0 < β}

/-- Exponential suppression in the true, normalized quenched ensemble. -/
def raySuppressed (Γ β : ℝ) (K : Kern) (A : Set Kern) :=
  ∃ (a C : ℝ) (B : ∀ n, Set (Sample n)), 0 < a ∧ 0 < C ∧ SmallEvent disorder B ∧
    ∀ᶠ n in atTop, ∀ g ∉ B n,
      (tiltedPathLaw Γ β K g).real (Qblock β ⁻¹' A) ≤ C * Real.exp (-(n*a))

theorem ray_bad_small {B : ∀ n, Set (Sample n)} {C : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n in atTop, (disorder n).real (B n) ≤ C * Real.exp (-(n*c))) :
    SmallEvent disorder B := by
  have a : Tendsto (fun n => (disorder n).real (B n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (volume_exp_zero hc C)
      (Eventually.of_forall fun _ => measureReal_nonneg) h
  have t := ENNReal.tendsto_ofReal a
  rw [ENNReal.ofReal_zero] at t
  exact t.congr fun _ => ENNReal.ofReal_toReal (measure_ne_top _ _)

theorem ray_bad_union {A B : ∀ n, Set (Sample n)} (a : SmallEvent disorder A)
    (b : SmallEvent disorder B) : SmallEvent disorder (fun n => A n ∪ B n) := by
  unfold SmallEvent at *
  have h := a.add b
  rw [zero_add] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun n => measure_union_le _ _)

theorem ray_suppressed_off (hg : 0 ≤ Γ) (hb : 0 < β) {A : Set Kern}
    (o : IsOpen A) (h : optimizerSet β (physicalF Γ β) K ⊆ A) : raySuppressed Γ β K Aᶜ := by
  have k : IsCompact (optimizerSet β (physicalF Γ β) K) :=
    contact_compact hg hb (physicalF_exact hg hb) K
  obtain ⟨r,hr,e⟩ := k.exists_thickening_subset_open o h
  obtain ⟨a,C,B,ha,hC,hB,f⟩ := marked_tube hg hb (physicalF_exact hg hb) K r hr
  refine ⟨a,C,B,ha,hC,hB,?_⟩
  filter_upwards [f] with n s
  intro g b
  have := tilted_prob hg hb K g
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (s g b)
  exact fun p hp Y y => le_of_not_gt (fun l => hp (e (Metric.mem_thickening_iff.mpr ⟨Y,y,l⟩)))

theorem ray_suppressed_avoids (hg : 0 ≤ Γ) (hb : 0 < β) {A : Set Kern}
    (ha : raySuppressed Γ β K A) (d : D ∈ optimizerSet β (physicalF Γ β) K) :
    D ∉ interior A := by
  intro t
  obtain ⟨r,hr,l⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp t)
  obtain ⟨a,C,B,p,_,b,f⟩ := ha
  obtain ⟨c,R,E,hc,_,e⟩ := ray_mass_uniform hg hb K hr (half_pos p)
  have s := ray_bad_small hc (e.mono fun _ h => h.1)
  obtain ⟨n,y,h,z,⟨g,v⟩⟩ := (e.and (f.and
    (((volume_exp_zero (half_pos p) C).eventually (gt_mem_nhds zero_lt_one)).and
      (small_witness (ray_bad_union s b))))).exists
  have := tilted_prob hg hb K g
  have k := (y.2 g (fun i => v (Or.inl i)) D d).trans
    ((measureReal_mono (Set.preimage_mono l) (measure_ne_top _ _)).trans
      (h g (fun i => v (Or.inr i))))
  have x := mul_lt_mul_of_pos_right z (Real.exp_pos (-(n*(a/2))))
  rw [one_mul,mul_assoc,← Real.exp_add,show -(↑n*(a/2)) + -(↑n*(a/2)) = -(↑n*a) by ring] at x
  exact x.not_ge k

theorem ray_support_exact (hg : 0 ≤ Γ) (hb : 0 < β) (K D : Kern) :
    D ∈ optimizerSet β (physicalF Γ β) K ↔
    ∀ r : ℝ, 0 < r → ¬ raySuppressed Γ β K (Metric.ball D r) := by
  constructor
  · intro d r hr h
    exact ray_suppressed_avoids hg hb h d
      (by rw [Metric.isOpen_ball.interior_eq];exact Metric.mem_ball_self hr)
  intro h
  by_contra e
  have t : IsCompact (optimizerSet β (physicalF Γ β) K) :=
    contact_compact hg hb (physicalF_exact hg hb) K
  obtain ⟨r,hr,v⟩ := Metric.isOpen_iff.mp t.isClosed.isOpen_compl D e
  obtain ⟨a,C,B,ha,hC,b,f⟩ := marked_tube hg hb (physicalF_exact hg hb) K (r/2) (half_pos hr)
  apply h (r/2) (half_pos hr)
  refine ⟨a,C,B,ha,hC,b,?_⟩
  filter_upwards [f] with n j
  intro g w
  have := tilted_prob hg hb K g
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (j g w)
  intro p hp Y y
  have q := Metric.mem_ball.mp (show Qblock β p ∈ Metric.ball D (r/2) from hp)
  exact le_of_not_gt (fun u => v (Metric.mem_ball.mpr
    ((dist_triangle Y (Qblock β p) D).trans_lt (by rw [dist_comm Y];linarith))) y)

-- REPORTS
end SK
end
end

/- Source module SKRayLaw -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000
variable {Γ β w u ε δ r c : ℝ} {K D Y : Kern} {n : ℕ} {hb : 0 < β}
open scoped ProbabilityTheory
variable {hg : 0 ≤ Γ} {ρ : ProbabilityMeasure CloneRetained} {x : CloneRetained}

/-- Fixed-mark thermodynamic limits of the full original disorder-shared replica panel. -/
def rayLimit (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) (ρ : ProbabilityMeasure CloneRetained) :=
  ∃ (N : ℕ → ℕ) (i : ∀ m, Fin (N m)), Tendsto N atTop atTop ∧
    Tendsto (fun m => cloneRetainedLaw hg hb 0 K (i m)) atTop (𝓝 ρ)

theorem ray_extract (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) {N : ℕ → ℕ}
    (l : Tendsto N atTop atTop) (i : ∀ m, Fin (N m)) :
    ∃ (φ : ℕ → ℕ) (ρ : ProbabilityMeasure CloneRetained), StrictMono φ ∧
      Tendsto (fun m => cloneRetainedLaw hg hb 0 K (i (φ m))) atTop (𝓝 ρ) ∧
      rayLimit hg hb K ρ := by
  obtain ⟨φ,ρ,p,t⟩ := clone_original_retained_extract hg hb N (fun _ => 0) (fun _ => K)
    i (cloneMarkJumpCost Γ β 0 K) (fun _ => le_rfl)
  exact ⟨φ,ρ,p,t,N ∘ φ,fun m => i (φ m),l.comp p.tendsto_atTop,t⟩

theorem ray_limit_exists (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) :
    ∃ ρ, rayLimit hg hb K ρ := by
  obtain ⟨_,ρ,_,_,a⟩ := ray_extract hg hb K (N:=Nat.succ) (tendsto_add_atTop_nat 1)
    (fun _ => Fin.last _)
  exact ⟨ρ,a⟩

theorem ray_quenched_cut (hg : 0 ≤ Γ) (hb : 0 < β) (i : Fin n)
    {U : Set CloneRetained} (o : MeasurableSet U) (B : Set (Sample n)) {b : ℝ≥0∞}
    (q : ∀ g ∉ B, cloneOriginalInfinite Γ β 0 K g (cloneRetainedActual β i ⁻¹' U) ≤ b) :
    (cloneRetainedLaw hg hb 0 K i).toMeasure U ≤ disorder n B + b := by
  let κ := cloneOriginalInfiniteKernel (n:=n) hg hb 0 K
  let E := toMeasurable (disorder n) B
  have e : MeasurableSet E := measurableSet_toMeasurable _ _
  change ((κ ∘ₘ disorder n).map (cloneRetainedActual β i)) U ≤ _
  rw [Measure.map_apply (clone_retained_actual_meas β i) o,
    Measure.bind_apply (clone_retained_actual_meas β i o) κ.aemeasurable]
  refine (lintegral_mono (g := fun g => E.indicator (fun _ => (1:ℝ≥0∞)) g + b) ?_).trans_eq ?_
  · intro g
    dsimp only
    by_cases h : g ∈ E
    · rw [Set.indicator_of_mem h]
      exact prob_le_one.trans (le_add_of_nonneg_right bot_le)
    rw [Set.indicator_of_notMem h,zero_add]
    exact q g (fun a => h (subset_toMeasurable _ _ a))
  rw [lintegral_add_left (measurable_const.indicator e),lintegral_indicator e]
  simp [E]

theorem ray_limit_avoids (l : rayLimit hg hb K ρ) {U : Set CloneRetained}
    (o : IsOpen U) {B : ∀ n, Set (Sample n)} (b : SmallEvent disorder B)
    {C : ℝ} (hc : 0 < c)
    (q : ∀ᶠ n in atTop, ∀ i : Fin n, ∀ g ∉ B n,
      cloneOriginalInfinite Γ β 0 K g (cloneRetainedActual β i ⁻¹' U) ≤
        ENNReal.ofReal (C * Real.exp (-(n*c)))) :
    ρ.toMeasure U = 0 := by
  obtain ⟨N,i,t,e⟩ := l
  have a := ENNReal.tendsto_ofReal (volume_exp_zero hc C)
  rw [ENNReal.ofReal_zero] at a
  unfold SmallEvent at b
  have v := (b.add a).comp t
  rw [zero_add] at v
  have w : Tendsto (fun m => (cloneRetainedLaw hg hb 0 K (i m)).toMeasure U) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [t.eventually q] with m d
    exact ray_quenched_cut hg hb (i m) o.measurableSet (B (N m)) (d (i m))
  exact nonpos_iff_eq_zero.mp
    ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto e o).trans_eq w.liminf_eq)

set_option maxHeartbeats 1600000 in
theorem ray_diagonal_meas (β : ℝ) (n : ℕ) : Measurable (Qblock (n:=n) β) := by
  have f : Measurable (fun p : History n => fun _ : Unit => p) :=
    Measurable.of_eval (fun _ => measurable_id)
  intro A hA
  have e := clone_panel_full_meas (n:=n) β () () hA
  exact f e

theorem ray_diagonal_event (hg : 0 ≤ Γ) (hb : 0 < β) (i : Fin n) (j : ℕ)
    (K : Kern) (g : Sample n) {A : Set Kern} (ha : MeasurableSet A) :
    cloneOriginalInfinite Γ β 0 K g
      (cloneRetainedActual β i ⁻¹' {x : CloneRetained | x.1 (j,j) ∈ A}) =
    tiltedPathLaw Γ β K g (Qblock β ⁻¹' A) := by
  have hp : ∀ _ : ℕ, IsProbabilityMeasure (clonePanelMarked Γ β 0 K g) :=
    fun _ => clone_panel_marked_probability hg hb 0 K g
  change cloneOriginalInfinite Γ β 0 K g ((fun p => p j) ⁻¹' (Qblock β ⁻¹' A)) = _
  unfold cloneOriginalInfinite
  rw [← Measure.map_apply (measurable_pi_apply j) (ray_diagonal_meas β n ha),
    @Measure.infinitePi_map_eval ℕ (fun _ => History n) _ (fun _ => clonePanelMarked Γ β 0 K g) hp j]
  rfl

-- REPORTS
end SK
end
end

/- Source module SKRayChoice -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000
variable {Γ β w u ε δ r c : ℝ} {K D Y : Kern} {n : ℕ} {hb : 0 < β}
open scoped ProbabilityTheory
variable {hg : 0 ≤ Γ} {ρ : ProbabilityMeasure CloneRetained} {x : CloneRetained}

theorem ray_open_escape (l : rayLimit hg hb K ρ) (s : x ∈ ρ.toMeasure.support)
    (j : ℕ) {A : Set Kern} (o : IsOpen A) (p : raySuppressed Γ β K A) :
    x.1 (j,j) ∉ A := by
  intro a
  let U := {x : CloneRetained | x.1 (j,j) ∈ A}
  have ho : IsOpen U := o.preimage ((continuous_apply _).comp continuous_fst)
  have h := (Measure.mem_support_iff_forall _).mp s U (ho.mem_nhds a)
  obtain ⟨c,C,B,hc,hC,b,f⟩ := p
  apply h.ne'
  apply ray_limit_avoids l ho b (C:=C) hc
  filter_upwards [f] with n e i g v
  have := tilted_prob hg hb K g
  unfold U
  rw [ray_diagonal_event hg hb i j K g o.measurableSet]
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr (e g v)

theorem ray_support_optimal (l : rayLimit hg hb K ρ) (s : x ∈ ρ.toMeasure.support) (j : ℕ) :
    x.1 (j,j) ∈ optimizerSet β (physicalF Γ β) K := by
  apply (ray_support_exact hg hb K _).mpr
  intro r p h
  exact ray_open_escape l s j Metric.isOpen_ball h (Metric.mem_ball_self p)

theorem ray_ordered (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (y : Y ∈ optimizerSet β (physicalF Γ β) (u • probeMark hb w)) (hu : 0 < u) :
    oscProbe β D w ≤ oscProbe β Y w := by
  rw [← probe_pair hb,← probe_pair hb]
  apply ordered_centers hg hb (physicalF_exact hg hb) (K:=0) _ _ hu
  · simpa only [zero_add,zero_smul] using d
  · simpa only [zero_add] using y

theorem ray_probe_regular {A : Kern} (hb : 0 < β)
    (a : u ∉ ambiguousAt β (physicalF Γ β) 0 (probeMark hb w))
    (p : D ∈ optimizerSet β (physicalF Γ β) (u • probeMark hb w))
    (q : A ∈ optimizerSet β (physicalF Γ β) (u • probeMark hb w)) :
    oscProbe β D w = oscProbe β A w := by
  rw [← probe_pair hb,← probe_pair hb]
  apply regular_direction a <;> rwa [zero_add]

theorem ray_small_regular (hg : 0 ≤ Γ) (hb : 0 < β) (w : ℝ) (he : 0 < ε) :
    ∃ u ∈ Ioo 0 ε, u ∉ ambiguousAt β (physicalF Γ β) 0 (probeMark hb w) := by
  have a := isOpen_Ioo.measure_pos volume (Set.nonempty_Ioo.mpr he)
  have b := ambiguity_countable hg hb (physicalF_exact hg hb) 0 (probeMark hb w)
  exact Set.not_subset.mp (fun m => a.not_ge ((measure_mono m).trans_eq (b.measure_zero volume)))

theorem ray_probe_cont (hb : 0 < β) (w : ℝ) : Continuous (fun D : Kern => oscProbe β D w) := by
  simp_rw [← probe_pair hb]
  exact continuous_id.inner continuous_const

theorem ray_regular_selection (hg : 0 ≤ Γ) (hb : 0 < β)
    (a : u ∉ ambiguousAt β (physicalF Γ β) 0 (probeMark hb w)) (hu : 0 < u) :
    ∃ d : ℝ, (∀ Y ∈ optimizerSet β (physicalF Γ β) 0, oscProbe β Y w ≤ d) ∧
      (∀ ρ, rayLimit hg hb (u • probeMark hb w) ρ →
        ∀ x ∈ ρ.toMeasure.support, ∀ j, oscProbe β (x.1 (j,j)) w = d) ∧
      ∀ r : ℝ, 0 < r → raySuppressed Γ β (u • probeMark hb w)
        {D | |oscProbe β D w - d| < r}ᶜ := by
  obtain ⟨D,p⟩ := all_marks_attain hg hb (physicalF_exact hg hb) (u • probeMark hb w)
  refine ⟨oscProbe β D w,fun _ y => ray_ordered hg hb y p hu,
    fun _ l _ s j => ray_probe_regular hb a (ray_support_optimal l s j) p,?_⟩
  intro r hr
  apply ray_suppressed_off hg hb (isOpen_lt ((ray_probe_cont hb w).sub continuous_const).abs
    continuous_const)
  intro Y y
  change |oscProbe β Y w - oscProbe β D w| < r
  rw [ray_probe_regular hb a y (A:=D) p,sub_self,abs_zero]
  exact hr

-- REPORTS
end SK
end
end

/- Source module SKRayStatic -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000
variable {Γ β w u ε δ r c : ℝ} {K D Y : Kern} {n : ℕ} {hb : 0 < β}
open scoped ProbabilityTheory
variable {hg : 0 ≤ Γ} {ρ : ProbabilityMeasure CloneRetained} {x : CloneRetained}

def rayMoving (hb : 0 < β) (j k : ℕ) (ε : ℝ) :=
  {x : CloneRetained | ε^2 < ‖x.1 (j,k)-cloneStaticProjection hb (x.1 (j,k))‖^2}

theorem ray_moving_open (hb : 0 < β) (j k : ℕ) (ε : ℝ) :
    IsOpen (rayMoving hb j k ε) := by
  have d : Continuous (fun x : CloneRetained => x.1 (j,k)) :=
    (continuous_apply _).comp continuous_fst
  exact isOpen_lt continuous_const ((d.sub ((clone_static_projection_cont hb).comp d)).norm.pow 2)

theorem ray_pair_event (hg : 0 ≤ Γ) (hb : 0 < β) (i : Fin n) {j k : ℕ} (p : j ≠ k)
    (ε : ℝ) (K : Kern) (g : Sample n) :
    cloneOriginalInfinite Γ β 0 K g (cloneRetainedActual β i ⁻¹' rayMoving hb j k ε) =
      ((tiltedPathLaw Γ β K g).prod (tiltedPathLaw Γ β K g)) (nonstaticEvent β ε n) := by
  have hp : ∀ _ : ℕ, IsProbabilityMeasure (clonePanelMarked Γ β 0 K g) :=
    fun _ => clone_panel_marked_probability hg hb 0 K g
  have e : cloneRetainedActual β i ⁻¹' rayMoving hb j k ε =
      (fun z : ℕ → History n => (z j,z k)) ⁻¹' nonstaticEvent β ε n := by
    ext z
    change ε^2 < ‖Rblock β (z j) (z k) - cloneStaticProjection hb (Rblock β (z j) (z k))‖^2 ↔
      ε^2 < nonstaticSq β (z j,z k)
    rw [clone_nonstatic_norm_actual]
  unfold cloneOriginalInfinite
  rw [e,← Measure.map_apply ((measurable_pi_apply j).prodMk (measurable_pi_apply k))
    (nonstatic_event_meas β ε n),
    @Measure.infinitePi_map_eval_prod ℕ (fun _ => History n) _ (fun _ => clonePanelMarked Γ β 0 K g)
      hp j k p]
  rfl

theorem ray_pair_exp (hg : 0 ≤ Γ) (hb : 0 < β) (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ K : Kern, ‖K‖ < a/8 →
      ∀ᶠ n in atTop, ∀ g : Sample n,
        ((tiltedPathLaw Γ β K g).prod (tiltedPathLaw Γ β K g)).real (nonstaticEvent β ε n)
          ≤ Real.exp (-(n*(a/2))) := by
  obtain ⟨a,p,t⟩ := two_replica_exp hg hb he
  refine ⟨a,p,fun K h => ?_⟩
  filter_upwards [t] with n f g
  have := tilted_prob hg hb K g
  have := gibbs_probability (energy g) hg hb.le
  refine (cost_prod (mark_cost hg hb K g) _).trans
    ((mul_le_mul_of_nonneg_left (f (energy g)) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg (α:=ℝ) n)]

/-- The bound is simultaneous on the entire support, for distinct replicas only.
The smallness threshold is chosen *after* the nonstatic tolerance. -/
theorem ray_static_uniform (hg : 0 ≤ Γ) (hb : 0 < β) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ K : Kern, ‖K‖ < r → ∀ ρ, rayLimit hg hb K ρ →
      ∀ x ∈ ρ.toMeasure.support, ∀ j k : ℕ, j ≠ k →
        ‖x.1 (j,k)-cloneStaticProjection hb (x.1 (j,k))‖ ≤ ε := by
  obtain ⟨a,p,t⟩ := ray_pair_exp hg hb he
  refine ⟨a/8,by positivity,?_⟩
  intro K h ρ l x s j k b
  have w : ρ.toMeasure (rayMoving hb j k ε) = 0 := by
    apply ray_limit_avoids l (ray_moving_open hb j k ε) (B:=fun _ => ∅)
      (by simp [SmallEvent]) (C:=1) (half_pos p)
    filter_upwards [t K h] with n f i g _
    have := tilted_prob hg hb K g
    rw [one_mul,ray_pair_event hg hb i b]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).mpr (f g)
  by_contra! z
  have u : x ∈ rayMoving hb j k ε := pow_lt_pow_left₀ z he.le (by decide : 2 ≠ 0)
  exact ((Measure.mem_support_iff_forall _).mp s _ ((ray_moving_open hb j k ε).mem_nhds u)).ne' w

-- REPORTS
end SK
end
end

/- Source module SKRayDouble -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000
variable {Γ β w u ε δ r c : ℝ} {K D Y : Kern} {n : ℕ} {hb : 0 < β}
open scoped ProbabilityTheory
variable {hg : 0 ≤ Γ} {ρ : ProbabilityMeasure CloneRetained} {x : CloneRetained}

variable {P : ℕ → ProbabilityMeasure CloneRetained} {v : ℕ → ℝ}

/-- Support points in the outer limit lift to a *single sequence of full panels*.
All coordinates of the same replica array converge together. -/
theorem ray_support_lift (l : Tendsto P atTop (𝓝 ρ)) (s : x ∈ ρ.toMeasure.support) :
    ∃ (φ : ℕ → ℕ) (z : ℕ → CloneRetained), Tendsto φ atTop atTop ∧
      Tendsto z atTop (𝓝 x) ∧ ∀ m, z m ∈ (P (φ m)).toMeasure.support := by
  let := TopologicalSpace.metrizableSpaceMetric CloneRetained
  let r := fun m : ℕ => 1/((m:ℝ)+1)
  have u (m : ℕ) : 0 < r m := by unfold r; positivity
  have h (m : ℕ) : ∃ n ≥ m, ∃ z ∈ (P n).toMeasure.support, dist z x < r m := by
    have p := (Measure.mem_support_iff_forall _).mp s _ (Metric.ball_mem_nhds x (u m))
    have a := ProbabilityMeasure.le_liminf_measure_open_of_tendsto l (G:=Metric.ball x (r m)) Metric.isOpen_ball
    obtain ⟨n,e,b⟩ := ((eventually_ge_atTop m).and (eventually_lt_of_lt_liminf (p.trans_le a))).exists
    refine ⟨n,e,?_⟩
    by_contra! f
    have k : Metric.ball x (r m) ⊆ (P n).toMeasure.supportᶜ :=
      fun y hy t => (f y t).not_gt (Metric.mem_ball.mp hy)
    exact b.not_ge ((measure_mono k).trans_eq Measure.measure_compl_support)
  choose φ a z b f using h
  refine ⟨φ,z,tendsto_atTop_mono a tendsto_id,Metric.tendsto_nhds.mpr ?_,b⟩
  intro ε he
  have l0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact (l0.eventually (gt_mem_nhds he)).mono fun m g => (f m).trans g

/-- Compactness for fixed-mark thermodynamic laws, uniform in bounded strengths. -/
theorem ray_double_compact (hg : 0 ≤ Γ) (hb : 0 < β)
    (l : Tendsto v atTop (𝓝 0)) (p : ∀ m, rayLimit hg hb (v m • probeMark hb w) (P m)) :
    ∃ (φ : ℕ → ℕ) (ρ : ProbabilityMeasure CloneRetained),
      StrictMono φ ∧ Tendsto (P ∘ φ) atTop (𝓝 ρ) := by
  let A := fun m => cloneMarkJumpCost Γ β 0 (v m • probeMark hb w)
  have t : Tendsto A atTop (𝓝 (cloneMarkJumpCost Γ β 0 0)) := by
    have e : Tendsto (fun m => v m • probeMark hb w) atTop (𝓝 0) := by
      simpa using l.smul_const (probeMark hb w)
    unfold A cloneMarkJumpCost
    exact ((e.norm.add_const _).const_mul _).add_const _
  obtain ⟨C,b⟩ := t.bddAbove_range
  let S := {ν : ProbabilityMeasure CloneRetained | ∃ m n, ∃ i : Fin n,
    ν = cloneRetainedLaw hg hb 0 (v m • probeMark hb w) i}
  have ht : IsTightMeasureSet {((ν : ProbabilityMeasure CloneRetained) : Measure CloneRetained) | ν ∈ S} := by
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε he
    obtain ⟨Q,q,d⟩ := clone_all_mark_bounds_compact hg hb C he
    refine ⟨Q,q,?_⟩
    rintro _ ⟨_,⟨m,n,i,rfl⟩,rfl⟩
    exact d n 0 _ i (b (mem_range_self m))
  have k : IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet ht
  have j (m : ℕ) : P m ∈ closure S := by
    obtain ⟨N,i,_,r⟩ := p m
    exact isClosed_closure.mem_of_tendsto r
      (Eventually.of_forall fun a => subset_closure (show _ ∈ S from ⟨m,N a,i a,rfl⟩))
  obtain ⟨ρ,_,φ,f,g⟩ := k.isSeqCompact j
  exact ⟨φ,ρ,f,g⟩

/-- This definition enforces the volume-first order. The law after removing
the oscillator need not be sampled by a zero-field finite-volume sequence. -/
def rayRemoved (hg : 0 ≤ Γ) (hb : 0 < β) (w : ℝ) (ρ : ProbabilityMeasure CloneRetained) :=
  ∃ (v : ℕ → ℝ) (P : ℕ → ProbabilityMeasure CloneRetained),
    Tendsto v atTop (𝓝 0) ∧ Tendsto P atTop (𝓝 ρ) ∧
    ∀ m, 0 < v m ∧ rayLimit hg hb (v m • probeMark hb w) (P m)

theorem ray_removed_exists (hg : 0 ≤ Γ) (hb : 0 < β) (w : ℝ) :
    ∃ ρ, rayRemoved hg hb w ρ := by
  let v := fun m : ℕ => 1/((m:ℝ)+1)
  have l : Tendsto v atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose P p using fun m => ray_limit_exists hg hb (v m • probeMark hb w)
  obtain ⟨φ,ρ,h,t⟩ := ray_double_compact hg hb l p
  exact ⟨ρ,v ∘ φ,P ∘ φ,l.comp h.tendsto_atTop,t,fun m => ⟨by simp [v]; positivity,p _⟩⟩

-- REPORTS
end SK
end
end

/- Source module SKRayFace -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000
variable {Γ β w u ε δ r c : ℝ} {K D Y : Kern} {n : ℕ} {hb : 0 < β}
open scoped ProbabilityTheory
variable {hg : 0 ≤ Γ} {ρ : ProbabilityMeasure CloneRetained} {x : CloneRetained}

/-- Every supporting array arises as one simultaneous limit of physical
fixed-positive-mark optimizer panels in the given direction. -/
theorem ray_lift_removed (l : rayRemoved hg hb w ρ) (s : x ∈ ρ.toMeasure.support) :
    ∃ (v : ℕ → ℝ) (P : ℕ → ProbabilityMeasure CloneRetained) (z : ℕ → CloneRetained),
      Tendsto v atTop (𝓝 0) ∧ Tendsto P atTop (𝓝 ρ) ∧ Tendsto z atTop (𝓝 x) ∧
      ∀ i, 0 < v i ∧ rayLimit hg hb (v i • probeMark hb w) (P i) ∧
        z i ∈ (P i).toMeasure.support ∧
        ∀ j, (z i).1 (j,j) ∈ optimizerSet β (physicalF Γ β) (v i • probeMark hb w) := by
  obtain ⟨v,P,t,p,h⟩ := l
  obtain ⟨φ,z,f,g,d⟩ := ray_support_lift p s
  exact ⟨v ∘ φ,P ∘ φ,z,t.comp f,p.comp f,g,fun i =>
    ⟨(h _).1,(h _).2,d i,ray_support_optimal (h _).2 (d i)⟩⟩

theorem ray_removed_static (l : rayRemoved hg hb w ρ) (s : x ∈ ρ.toMeasure.support)
    {j k : ℕ} (d : j ≠ k) :
    x.1 (j,k) = cloneStaticProjection hb (x.1 (j,k)) := by
  obtain ⟨v,P,z,t,_,f,b⟩ := ray_lift_removed l s
  have m : Tendsto (fun i => v i • probeMark hb w) atTop (𝓝 0) := by
    simpa using t.smul_const (probeMark hb w)
  have y : Tendsto (fun i => (z i).1 (j,k)) atTop (𝓝 (x.1 (j,k))) :=
    (tendsto_pi_nhds.mp ((continuous_fst.tendsto x).comp f) _)
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨r,hr,u⟩ := ray_static_uniform hg hb he
  rw [zero_add]
  apply le_of_tendsto (y.sub (((clone_static_projection_cont hb).tendsto _).comp y)).norm
  filter_upwards [m.norm.eventually (gt_mem_nhds (by simpa using hr : ‖(0:Kern)‖ < r))]
    with i h
  exact u _ h _ (b i).2.1 _ (b i).2.2.1 _ _ d

theorem ray_removed_face (l : rayRemoved hg hb w ρ) (s : x ∈ ρ.toMeasure.support)
    (j : ℕ) :
    x.1 (j,j) ∈ optimizerSet β (physicalF Γ β) 0 ∧
    FromRight β (physicalF Γ β) (probeMark hb w) (x.1 (j,j)) ∧
    ∀ D ∈ optimizerSet β (physicalF Γ β) 0, oscProbe β D w ≤ oscProbe β (x.1 (j,j)) w := by
  obtain ⟨v,P,z,t,_,f,b⟩ := ray_lift_removed l s
  let Y := fun i => (z i).1 (j,j)
  have hY : Tendsto Y atTop (𝓝 (x.1 (j,j))) := tendsto_pi_nhds.mp ((continuous_fst.tendsto x).comp f) _
  have y : FromRight β (physicalF Γ β) (probeMark hb w) (x.1 (j,j)) :=
    ⟨v,Y,t,hY,fun i => ⟨(b i).1,(b i).2.2.2 j⟩⟩
  have m : Tendsto (fun i => v i • probeMark hb w) atTop (𝓝 0) := by
    simpa using t.smul_const (probeMark hb w)
  obtain ⟨Z,φ,h,k,a⟩ := perturbed_subseq hg hb (physicalF_exact hg hb) (v:=Y) m
    (fun i => (b i).2.2.2 j)
  have e := tendsto_nhds_unique k (hY.comp h.tendsto_atTop)
  refine ⟨e ▸ a,y,fun D d => ?_⟩
  rw [← probe_pair hb,← probe_pair hb]
  exact right_maximizes hg hb (physicalF_exact hg hb) y d

theorem ray_removed_common {σ : ProbabilityMeasure CloneRetained} {y : CloneRetained}
    (l : rayRemoved hg hb w ρ) (s : x ∈ ρ.toMeasure.support)
    (h : rayRemoved hg hb w σ) (t : y ∈ σ.toMeasure.support) (j k : ℕ) :
    oscProbe β (x.1 (j,j)) w = oscProbe β (y.1 (k,k)) w := by
  have a := ray_removed_face l s j
  have b := ray_removed_face h t k
  exact le_antisymm (b.2.2 _ a.1) (a.2.2 _ b.1)

-- REPORTS
end SK
end
end

/- Source module SKRaySecant -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000
variable {Γ β w u ε δ r c : ℝ} {K D Y : Kern} {n : ℕ} {hb : 0 < β}
open scoped ProbabilityTheory
variable {hg : 0 ≤ Γ} {ρ : ProbabilityMeasure CloneRetained} {x : CloneRetained}

theorem ray_removed_has_point (hg : 0 ≤ Γ) (hb : 0 < β) (w : ℝ) :
    ∃ ρ, rayRemoved hg hb w ρ ∧ ∃ x, x ∈ ρ.toMeasure.support := by
  obtain ⟨ρ,t⟩ := ray_removed_exists hg hb w
  exact ⟨ρ,t,(show ∀ᵐ x ∂ρ.toMeasure, x ∈ ρ.toMeasure.support from Measure.support_mem_ae).exists⟩

theorem ray_removed_slope (l : rayRemoved hg hb w ρ) (s : x ∈ ρ.toMeasure.support) (j : ℕ) :
    HasDerivWithinAt (fun t : ℝ => envelope β (physicalF Γ β) (t • probeMark hb w))
      (oscProbe β (x.1 (j,j)) w) (Ioi 0) 0 := by
  obtain ⟨D,d,y⟩ := probe_cap_exists hg hb (physicalF_exact hg hb) w
  have a := ray_removed_face l s j
  exact (le_antisymm (a.2.2 D d) (y.1 _ a.1)) ▸ y.2.1

theorem ray_thermodynamic_upper (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SecantUpper Γ hb D) (hw : 0 < w)
    (y : Y ∈ optimizerSet β (physicalF Γ β) 0) :
    oscProbe β Y w ≤ oscProbe β D w := by
  apply le_of_forall_pos_le_add
  intro ε h
  obtain ⟨u,p,b⟩ := s w hw ε h
  have f := physicalF_exact hg hb
  have a := contact_compare hg hb f (D:=Y) (K:=0) y (u • probeMark hb w)
  rw [zero_sub,inner_neg_right,real_inner_smul_right,probe_pair] at a
  have z := le_of_tendsto ((marked_pressure_limit hg hb f (u • probeMark hb w)).sub
    (marked_pressure_limit hg hb f 0)) b
  apply le_of_mul_le_mul_left _ p
  linarith

/-- A single *right-selected* panel suffices at each frequency. No choice
of center is made here, so this applies to the same given canonical D. -/
theorem ray_secant_iff (hg : 0 ≤ Γ) (hb : 0 < β) (D : Kern) :
    SecantUpper Γ hb D ↔
    ∀ w : ℝ, 0 < w → ∃ ρ, rayRemoved hg hb w ρ ∧
      ∃ x ∈ ρ.toMeasure.support, ∃ j : ℕ, oscProbe β (x.1 (j,j)) w ≤ oscProbe β D w := by
  constructor
  · intro s w hw
    obtain ⟨ρ,l,x,b⟩ := ray_removed_has_point hg hb w
    exact ⟨ρ,l,x,b,0,ray_thermodynamic_upper hg hb s hw (ray_removed_face l b 0).1⟩
  intro h
  apply cap_inequality hg hb
  intro w hw Y y
  obtain ⟨ρ,l,x,b,j,t⟩ := h w hw
  exact ((ray_removed_face l b j).2.2 Y y.1).trans t

theorem ray_secant_iff_all (hg : 0 ≤ Γ) (hb : 0 < β) (D : Kern) :
    SecantUpper Γ hb D ↔
      ∀ w : ℝ, 0 < w → ∀ ρ, rayRemoved hg hb w ρ →
        ∀ x ∈ ρ.toMeasure.support, ∀ j : ℕ, oscProbe β (x.1 (j,j)) w ≤ oscProbe β D w := by
  constructor
  · exact fun s _ hw _ l _ p j => ray_thermodynamic_upper hg hb s hw (ray_removed_face l p j).1
  intro h
  apply (ray_secant_iff hg hb D).mpr
  intro w hw
  obtain ⟨ρ,l,x,b⟩ := ray_removed_has_point hg hb w
  exact ⟨ρ,l,x,b,0,h w hw ρ l x b 0⟩

/-- Exact event criterion in the normalized physical Gibbs law, including
optimizer phases that are invisible to the ordinary unmarked weak limit. -/
theorem ray_secant_iff_exp (hg : 0 ≤ Γ) (hb : 0 < β) (D : Kern) :
    SecantUpper Γ hb D ↔ ∀ w : ℝ, 0 < w → ∀ ε : ℝ, 0 < ε →
      raySuppressed Γ β 0 {Y | oscProbe β Y w < oscProbe β D w + ε}ᶜ := by
  constructor
  · intro s w hw ε he
    exact ray_suppressed_off hg hb (isOpen_lt (ray_probe_cont hb w) continuous_const)
      (fun _ y => (ray_thermodynamic_upper hg hb s hw y).trans_lt (lt_add_of_pos_right _ he))
  intro h
  apply cap_inequality hg hb
  intro w hw Y y
  apply le_of_forall_pos_le_add
  intro ε he
  by_contra! z
  apply ray_suppressed_avoids hg hb (h w hw ε he) y.1
  apply mem_interior_iff_mem_nhds.mpr
  exact mem_of_superset ((ray_probe_cont hb w).continuousAt.eventually (lt_mem_nhds z))
    (fun Y a => not_lt.mpr (le_of_lt (show oscProbe β D w + ε < oscProbe β Y w from a)))

-- REPORTS
end SK
end
end

/- Source module SKRayUniform -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000
variable {Γ β w u ε δ r c : ℝ} {K D Y : Kern} {n : ℕ} {hb : 0 < β}
open scoped ProbabilityTheory
variable {hg : 0 ≤ Γ} {ρ : ProbabilityMeasure CloneRetained} {x : CloneRetained}

/-- Every sufficiently small fixed positive strength, without genericity.
The asserted quenched concentration rate can depend on that strength. -/
theorem ray_uniform_pair (l : rayRemoved hg hb w ρ) (s : x ∈ ρ.toMeasure.support) (j : ℕ)
    (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ Ioo 0 r, ∀ Y ∈ optimizerSet β (physicalF Γ β) (u • probeMark hb w),
      oscProbe β (x.1 (j,j)) w ≤ oscProbe β Y w ∧
      oscProbe β Y w < oscProbe β (x.1 (j,j)) w + ε := by
  have a := ray_removed_face l s j
  by_contra! f
  choose v p Z z b using fun k : ℕ => f (1/((k:ℝ)+1)) (by positivity)
  have c : Tendsto v atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun k => (p k).1.le) (fun k => (p k).2.le)
  have d : Tendsto (fun k => v k • probeMark hb w) atTop (𝓝 0) := by
    simpa using c.smul_const (probeMark hb w)
  obtain ⟨A,φ,_,t,q⟩ := perturbed_subseq hg hb (physicalF_exact hg hb) (v:=Z) d z
  have m := ((ray_probe_cont hb w).tendsto A).comp t
  have y : oscProbe β (x.1 (j,j)) w + ε ≤ oscProbe β A w :=
    ge_of_tendsto' m fun k => b (φ k) (ray_ordered hg hb a.1 (z _) (p _).1)
  exact (lt_add_of_pos_right _ he).not_ge (y.trans (a.2.2 A q))

theorem ray_uniform_physical (l : rayRemoved hg hb w ρ) (s : x ∈ ρ.toMeasure.support) (j : ℕ)
    (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ Ioo 0 r, raySuppressed Γ β (u • probeMark hb w)
      {Y | |oscProbe β Y w - oscProbe β (x.1 (j,j)) w| < ε}ᶜ := by
  obtain ⟨r,p,f⟩ := ray_uniform_pair l s j he
  refine ⟨r,p,fun u h => ray_suppressed_off hg hb
    (isOpen_lt ((ray_probe_cont hb w).sub continuous_const).abs continuous_const) ?_⟩
  intro Y y
  obtain ⟨a,b⟩ := f u h Y y
  change |oscProbe β Y w - oscProbe β (x.1 (j,j)) w| < ε
  rw [abs_of_nonneg (sub_nonneg.mpr a)]
  linarith

/-- An exposed excess persists in every sufficiently small positive original
Gibbs ensemble, even if its probability vanished at exactly zero mark. -/
theorem ray_failure_persists (hg : 0 ≤ Γ) (hb : 0 < β)
    (h : ¬ SecantUpper Γ hb D) :
    ∃ w : ℝ, 0 < w ∧ ∃ ε : ℝ, 0 < ε ∧
      (∀ u : ℝ, 0 < u → raySuppressed Γ β (u • probeMark hb w)
        {Y | oscProbe β D w + ε < oscProbe β Y w}ᶜ) ∧
      (∀ u : ℝ, 0 < u → ∀ᶠ n in atTop,
        u * (oscProbe β D w + ε) <
          physicalPressure n Γ β (u • probeMark hb w) - physicalPressure n Γ β 0) := by
  rw [ray_secant_iff_all hg hb D] at h
  push Not at h
  obtain ⟨w,hw,ρ,l,x,s,j,v⟩ := h
  let ε := (oscProbe β (x.1 (j,j)) w - oscProbe β D w)/2
  have e : 0 < ε := half_pos (sub_pos.mpr v)
  have b : oscProbe β D w + ε < oscProbe β (x.1 (j,j)) w := by unfold ε;linarith
  have y := (ray_removed_face l s j).1
  refine ⟨w,hw,ε,e,fun u hu => ray_suppressed_off hg hb
    (isOpen_lt continuous_const (ray_probe_cont hb w))
    (fun _ a => b.trans_le (ray_ordered hg hb y a hu)),?_⟩
  intro u hu
  have f := physicalF_exact hg hb
  have a := contact_compare hg hb f (K:=0) (D:=x.1 (j,j)) y (u • probeMark hb w)
  rw [zero_sub,inner_neg_right,real_inner_smul_right,probe_pair] at a
  apply ((marked_pressure_limit hg hb f (u • probeMark hb w)).sub
    (marked_pressure_limit hg hb f 0)).eventually
  apply lt_mem_nhds
  linarith [mul_lt_mul_of_pos_left b hu]

-- REPORTS
end SK
end
end

/- Source module SKRayContact -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000
variable {Γ β w u ε δ r c : ℝ} {K D Y : Kern} {n : ℕ} {hb : 0 < β}
open scoped ProbabilityTheory
variable {hg : 0 ≤ Γ} {ρ : ProbabilityMeasure CloneRetained} {x : CloneRetained}

open ScalarCascade
variable {γ : ℝ}

/-- The hierarchy belongs to the actual corrected, selected array at the
right-selected limiting diagonal. The physical array is kept separate. -/
theorem ray_selected_contact (l : rayRemoved hg hb w ρ) (s : x ∈ ρ.toMeasure.support)
    (j : ℕ) (g : γ ∈ Ioo (1/4:ℝ) (1/2)) :
    let Y := x.1 (j,j)
    let X := shiftedMark (β^2/4) 0 Y
    ∃ N v π z η, SelectedArray Γ β γ X N v π ∧
      (∀ m, Hierarchy (overlapMarginal π) m (jointOverlaps π m)) ∧
      AdmissibleTop hb Y (overlapMarginal π) z ∧
      continuumPrice Γ β X (overlapMarginal π) = physicalF Γ β X ∧
      (∀ α : Measure ↥Band, IsProbabilityMeasure α → (∀ᵐ a ∂α, 0 ≤ a.val) →
        continuumPrice Γ β X (overlapMarginal π) ≤ continuumPrice Γ β X α) ∧
      actualForward hg hb X (overlapMarginal π) η ∧
      (∀ J : Kern, (∫ y, testedSite Γ β X J z.val y ∂(η z.val).toMeasure) = inner ℝ J Y) ∧
      z.val = (∫ y, (printedTerminalMean Γ β X z.val y)^2 ∂(η z.val).toMeasure) ∧
      β^2 * (∫ y, (deriv (printedTerminalMean Γ β X z.val) y)^2 ∂(η z.val).toMeasure) ≤ 1 ∧
      HasDerivWithinAt (fun u : ℝ => envelope β (physicalF Γ β) (u • probeMark hb w))
        (∫ y, testedSite Γ β X (probeMark hb w) z.val y ∂(η z.val).toMeasure) (Ioi 0) 0 := by
  intro Y X
  have a := (ray_removed_face l s j).1
  obtain ⟨N,v,π,b⟩ := selected_array hg hb g a
  obtain ⟨z,c⟩ := hierarchy_endpoint hg hb g.2 a b
  obtain ⟨m,h⟩ := selected_minimum hg hb g.2 a b
  obtain ⟨η,p,_,_,_,_,d,e,_⟩ := selected_forward hg hb g.2 a b c
  have k := minimizing_diagonal_test hg hb a m c p
  refine ⟨N,v,π,z,η,b,selected_hierarchy hg hb b,c,m,h,p,k,d,e,?_⟩
  rw [k,real_inner_comm,probe_pair]
  exact ray_removed_slope l s j

/-- The residual one-site inequality below is necessary as well as
sufficient, with no restriction on the supporting face or on q. -/
theorem ray_secant_iff_site (hg : 0 ≤ Γ) (hb : 0 < β) (D : Kern) :
    SecantUpper Γ hb D ↔
      ∀ w : ℝ, 0 < w → ∃ ρ, rayRemoved hg hb w ρ ∧
        ∃ x ∈ ρ.toMeasure.support, ∃ j : ℕ,
          let Y := x.1 (j,j)
          let X := shiftedMark (β^2/4) 0 Y
          ∃ N v π z η, SelectedArray Γ β (3/8) X N v π ∧
            AdmissibleTop hb Y (overlapMarginal π) z ∧
            continuumPrice Γ β X (overlapMarginal π) = physicalF Γ β X ∧
            actualForward hg hb X (overlapMarginal π) η ∧
            (∫ y, testedSite Γ β X (probeMark hb w) z.val y ∂(η z.val).toMeasure) ≤
              oscProbe β D w := by
  rw [ray_secant_iff hg hb D]
  constructor
  · intro h w hw
    obtain ⟨ρ,l,x,s,j,q⟩ := h w hw
    obtain ⟨N,v,π,z,η,b,_,c,m,_,p,k,_⟩ := ray_selected_contact l s j
      (show (3/8:ℝ) ∈ Ioo (1/4:ℝ) (1/2) by constructor <;> norm_num)
    refine ⟨ρ,l,x,s,j,N,v,π,z,η,b,c,m,p,?_⟩
    rw [k,real_inner_comm,probe_pair]
    exact q
  intro h w hw
  obtain ⟨ρ,l,x,s,j,N,v,π,z,η,_,c,m,p,q⟩ := h w hw
  have a := (ray_removed_face l s j).1
  have k := minimizing_diagonal_test hg hb a m c p (probeMark hb w)
  dsimp only at k
  rw [real_inner_comm,probe_pair] at k
  exact ⟨ρ,l,x,s,j,k ▸ q⟩

-- REPORTS
end SK
end
end

/- Source module SKRayBias -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000
variable {Γ β w u ε δ r c : ℝ} {K D Y : Kern} {n : ℕ} {hb : 0 < β}
open ActualTerminal ScalarCascade
variable {χ b M : ℝ} {C H R B P : ℝ → ℝ} {L J : Kern}
variable {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
  {η : ℝ → ProbabilityMeasure ℝ}

/-- The comparison before averaging over terminal bias. The positive part is
taken on the difference of the interactions, not on a signed connected row. -/
theorem ray_bias_current (hg : 0<Γ) (hb : 0<β)
    (hj : ∀ᵐ v ∂clock2, 0 ≤ J v) (hl : ∀ᵐ v ∂clock2, 0 ≤ L v)
    (hs : ∀ᵐ v ∂clock2,max 0 (J v-L v)=max 0 (J v.swap-L v.swap))
    (hp : r102CircleDyad β P =ᵐ[clock2] fun v => max 0 (J v-L v))
    (base : r102RingCov Γ β (r102OrdinaryMark β L) =ᵐ[clock2] r102CircleDyad β C)
    (h : ℝ) :
    let V := r102RingConnected Γ β h (r102OrdinaryMark β J)
    ∀ᵐ z ∂clock2, V z - r102CircleDyad β C z ≤
      β^2*squareTriple clock (r102CircleDyad β C) (r102CircleDyad β P) V z := by
  intro V
  filter_upwards [ae_clock,base,Measure.quasiMeasurePreserving_fst.ae
    (Measure.ae_ae_of_ae_prod base)] with x hx hx' hr
  have cmp := r102_actual_ordinary_mixed_comparison hg hb h hj hl hs hx.1 hx.2
  rw [hx'] at cmp
  refine cmp.trans_eq (congrArg (β^2 * ·) ?_)
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr,hp] with v hv ev
  rw [hv,←ev]

theorem ray_column_mass (hb : 0<β) (pC : Function.Periodic C β) (s : ℝ) :
    (∫ x,r102CircleDyad β C (x,s) ∂clock) = (∫ t in 0..β,C t)/β :=
  (eq_div_iff hb.ne').2 (by simpa only [mul_comm] using r102_circle_col_mass hb pC s)

/-- Ordinary time susceptibility for each real bias. No sign premise on V. -/
theorem ray_one_bias (hg : 0<Γ) (hb : 0<β)
    (tC : Tame C) (pC : Function.Periodic C β) (tP : Tame P) (pP : Function.Periodic P β)
    (hj : ∀ᵐ v ∂clock2, 0 ≤ J v) (hl : ∀ᵐ v ∂clock2, 0 ≤ L v)
    (hs : ∀ᵐ v ∂clock2,max 0 (J v-L v)=max 0 (J v.swap-L v.swap))
    (hp : r102CircleDyad β P =ᵐ[clock2] fun v => max 0 (J v-L v))
    (base : r102RingCov Γ β (r102OrdinaryMark β L) =ᵐ[clock2] r102CircleDyad β C)
    (h : ℝ) :
    let a := ∫ t in 0..β,C t
    let p := ∫ t in 0..β,P t
    let v := β * ∫ x, r102RingConnected Γ β h (r102OrdinaryMark β J) x ∂clock2
    v - a ≤ a * p * v := by
  intro a p v
  let V := r102RingConnected Γ β h (r102OrdinaryMark β J)
  have tV : Tame V :=
    ⟨(r102_right_actual_connected_joint hg.le hb _).comp (measurable_const.prodMk measurable_id),
      2, r102_right_actual_connected_bound hg.le hb h _⟩
  obtain ⟨i,e⟩ := whole_clock_current_integral clock (dyad_tame tC) (dyad_tame tP).1
    (tame_int (dyad_tame tP)) tV (ray_column_mass hb pC) (ray_column_mass hb pP)
  have iv : Integrable V clock2 := tame_int tV
  have ic : Integrable (r102CircleDyad β C) clock2 := tame_int (dyad_tame tC)
  have k := integral_mono_ae (iv.sub ic) (i.const_mul (β^2))
    (ray_bias_current hg hb hj hl hs hp base h)
  change (∫ x, V x - r102CircleDyad β C x ∂clock2) ≤
    ∫ x, β^2 * squareTriple clock (r102CircleDyad β C) (r102CircleDyad β P) V x ∂clock.prod clock at k
  rw [integral_sub iv ic, integral_const_mul,e] at k
  have m := mul_le_mul_of_nonneg_left k hb.le
  rw [mul_sub, right_periodic_mass_prod hb tC pC] at m
  apply m.trans_eq
  change β*(β^2*(a/β*(p/β)*(∫ x,V x ∂clock2)))=a*p*(β*(∫ x,V x ∂clock2))
  field_simp


theorem ray_current_algebra {d a p v : ℝ} (χ0 : 0 ≤ χ) (χ1 : χ < 1)
    (b0 : 0 ≤ b) (sm : χ*b < (1-χ)^2) (d0 : 0 ≤ d) (a1 : a ≤ 1)
    (step : d ≤ χ*a*(d+b)) (hp : p ≤ d+b) (one : v-χ ≤ χ*p*v) :
    d ≤ χ*b/(1-χ) ∧ 0 ≤ χ/(1-χ*p) ∧ χ/(1-χ*p) < 1 ∧ v ≤ χ/(1-χ*p) := by
  have dm := step.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right χ0 a1) (add_nonneg d0 b0))
  have l := sub_pos.mpr χ1
  have t : p*(1-χ) ≤ b := by linarith only [dm,mul_le_mul_of_nonneg_right hp l.le]
  have q : χ*p < 1-χ := by
    apply lt_of_mul_lt_mul_right _ l.le
    linarith only [sm,mul_le_mul_of_nonneg_left t χ0]
  have eq : χ < 1-χ*p := by linarith
  have e := χ0.trans_lt eq
  exact ⟨(le_div_iff₀ l).2 (by linarith only [dm]), div_nonneg χ0 e.le,
    (div_lt_one e).2 eq, (le_div_iff₀ e).2 (by linarith only [one])⟩

theorem ray_positive_geometry (hb : 0<β)
    (tC : Tame C) (tR : Tame R) (tB : Tame B)
    (pC : Function.Periodic C β) (pR : Function.Periodic R β) (pB : Function.Periodic B β)
    (bB : ∀ t, 0 ≤ B t) :
    let P := fun t => max 0 (R t+B t-C t)
    let E := fun t => max 0 (R t-C t)
    Tame P ∧ Function.Periodic P β ∧
      (∫ t in 0..β,P t) ≤ (∫ t in 0..β,E t)+(∫ t in 0..β,B t) := by
  intro P E
  have mx {F : ℝ→ℝ} (t : Tame F) : Tame (fun x => max 0 (F x)) := by
    obtain ⟨m,k,h⟩ := t
    exact ⟨measurable_const.max m,k,fun x => by
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le ((abs_nonneg _).trans (h x)) ((le_abs_self _).trans (h x))⟩
  have tP : Tame P := mx (tame_sub (tame_add tR tB) tC)
  have tE : Tame E := mx (tame_sub tR tC)
  have pP : Function.Periodic P β := by intro t; simp only [P,pR t,pB t,pC t]
  have pE : Function.Periodic E β := by intro t; simp only [E,pR t,pC t]
  refine ⟨tP,pP,?_⟩
  rw [←right_periodic_mass_prod hb tP pP, ←right_periodic_mass_prod hb tE pE,
    ←right_periodic_mass_prod hb tB pB, ←mul_add]
  apply mul_le_mul_of_nonneg_left _ hb.le
  have iE : Integrable (r102CircleDyad β E) clock2 := tame_int (dyad_tame tE)
  have iB : Integrable (r102CircleDyad β B) clock2 := tame_int (dyad_tame tB)
  rw [←integral_add iE iB]
  apply integral_mono (tame_int (dyad_tame tP)) (iE.add iB)
  intro v
  let t := β*(v.1-v.2)
  change max 0 (R t+B t-C t) ≤ max 0 (R t-C t)+B t
  exact max_le (add_nonneg (le_max_left _ _) (bB t)) (by linarith only [le_max_right (0:ℝ) (R t-C t)])

-- REPORTS
end SK
end
end

/- Source module SKRayClock -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000
variable {Γ β w u ε δ r c : ℝ} {K D Y : Kern} {n : ℕ} {hb : 0 < β}
open ActualTerminal ScalarCascade
variable {χ b M : ℝ} {C H R B P : ℝ → ℝ} {L J : Kern}
variable {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
  {η : ℝ → ProbabilityMeasure ℝ}

/-- A bounded nonnegative even periodic representative on the physical clock. -/
structure RayClock (β : ℝ) (C : ℝ → ℝ) (D : Kern) (M : ℝ) : Prop where
  meas : Measurable C
  period : Function.Periodic C β
  even : Function.Even C
  bound : ∀ t, C t ∈ Icc (0 : ℝ) M
  dyad : r102CircleDyad β C =ᵐ[clock2] D

theorem ray_tame (a : RayClock β C D M) : Tame C :=
  ⟨a.meas,M,fun t => (abs_of_nonneg (a.bound t).1).trans_le (a.bound t).2⟩

theorem ray_symmetric (a : RayClock β C D M) :
    ∀ᵐ v ∂clock2, D v = D v.swap := by
  filter_upwards [a.dyad,(Measure.measurePreserving_swap (μ:=clock)
    (ν:=clock)).quasiMeasurePreserving.ae a.dyad] with v h k
  rw [←h,←k]
  change C (β*(v.1-v.2))=C (β*(v.2-v.1))
  rw [show β*(v.2-v.1)=-(β*(v.1-v.2)) by ring, a.even _]

theorem ray_sym_diff {N : ℝ} (a : RayClock β C D M) (l : RayClock β H Y N) :
    ∀ᵐ v ∂clock2, max 0 (D v-Y v) = max 0 (D v.swap-Y v.swap) := by
  filter_upwards [ray_symmetric a,ray_symmetric l] with v h k
  rw [h,k]

theorem ray_nonneg (a : RayClock β C D M) : ∀ᵐ v ∂clock2, 0 ≤ D v :=
  a.dyad.mono fun _ h => (a.bound _).1.trans_eq h

theorem ray_plus {N : ℝ} (a : RayClock β C D M) (l : RayClock β H Y N) :
    RayClock β (fun t => C t+H t) (D+Y) (M+N) := by
  refine ⟨a.meas.add l.meas, fun t => by simp only [a.period t,l.period t],
    fun t => by simp only [a.even t,l.even t],fun t =>
      ⟨add_nonneg (a.bound t).1 (l.bound t).1,add_le_add (a.bound t).2 (l.bound t).2⟩,?_⟩
  filter_upwards [a.dyad,l.dyad,Lp.coeFn_add D Y] with v h k e
  exact (congrArg₂ (·+·) h k).trans e.symm

theorem ray_minus_top (hb : 0 < β) (h : RayClock β H Y 1)
    (q0 : 0 ≤ u) (floor : ∀ t, u ≤ H t) :
    RayClock β (fun t => H t-u) (Y-u • probeMark hb 0) 1 := by
  refine ⟨h.meas.sub measurable_const,fun t => by simp only [h.period t],
    fun t => by simp only [h.even t],fun t =>
      ⟨sub_nonneg.mpr (floor t),(sub_le_self _ q0).trans (h.bound t).2⟩,?_⟩
  have h0 : (fun _ : ℝ×ℝ => (1:ℝ)) =ᵐ[clock2] (probeMark hb 0 : Kern) := by
    filter_upwards [(osc_mem hb 0).coeFn_toLp] with v e
    simpa only [probeMark,oscillator,abs_zero,thermal_zero] using e.symm
  filter_upwards [h.dyad,h0,Lp.coeFn_smul u (probeMark hb 0),
    Lp.coeFn_sub Y (u • probeMark hb 0)] with v hy he a b
  change (u • probeMark hb 0 : Kern) v=u*probeMark hb 0 v at a
  change (Y-u • probeMark hb 0 : Kern) v=Y v-(u • probeMark hb 0 : Kern) v at b
  rw [b,a,←hy,←he,mul_one]
  rfl

theorem ray_physical_bias (hg : 0≤Γ) (hb : 0<β)
    (opt : Y ∈ optimizerSet β (physicalF Γ β) K)
    (p : AdmissibleTop hb Y α z)
    (a : actualForward hg hb (shiftedMark (β^2/4) K Y) α η)
    (price : continuumPrice Γ β (shiftedMark (β^2/4) K Y) α =
      physicalF Γ β (shiftedMark (β^2/4) K Y))
    (h : RayClock β H Y 1) (l : RayClock β B ((2/β^2) • K) M)
    (floor : ∀ t, z.val ≤ H t) :
    let J := r102PhysicalMarkedResidualField hb K Y z.val
    let μ := Measure.map (fun y : ℝ => y/β) (η z.val).toMeasure
    (fun v => ∫ x,r102RingConnected Γ β x (r102OrdinaryMark β J) v ∂μ)
      =ᵐ[clock2] r102CircleDyad β (fun t => H t-z.val) := by
  intro J μ
  have j := ray_plus (ray_minus_top hb h (p.2.1 z p.1).1 floor) l
  have eq := r102_actual_periodic_marked_contact_terminal_AE hg hb opt p a price
    (ray_tame j) j.period j.dyad
  filter_upwards [eq,h.dyad] with v e r
  have mf : Measurable (fun y : ℝ => y/β) := measurable_id.div_const _
  have m : Measurable (fun x => r102RingConnected Γ β x (r102OrdinaryMark β J) v) :=
    (r102_right_actual_connected_joint hg hb _).comp (measurable_id.prodMk measurable_const)
  rw [integral_map mf.aemeasurable m.aestronglyMeasurable]
  exact e.trans (congrArg (·-z.val) r.symm)

-- REPORTS
end SK
end
end

/- Source module SKRaySlope -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000
variable {Γ β w u ε δ r c : ℝ} {K D Y : Kern} {n : ℕ} {hb : 0 < β}
open ActualTerminal ScalarCascade
variable {χ b M : ℝ} {C H R B P : ℝ → ℝ} {L J : Kern}
variable {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
  {η : ℝ → ProbabilityMeasure ℝ}

/-- R102 Ch.6, the pure model. The same pressure contact supplies the
averaged current AND all real terminal slopes. K includes every auxiliary mark. -/
theorem ray_same_law_slope (hg : 0 < Γ) (hb : 0 < β)
    (ref : RayClock β C D 1)
    (base : r102RingCov Γ β (r102OrdinaryMark β D) =ᵐ[clock2] r102CircleDyad β C)
    (χ1 : (∫ t in 0..β,C t) < 1)
    (opt : Y ∈ optimizerSet β (physicalF Γ β) K)
    (p : AdmissibleTop hb Y α z)
    (price : continuumPrice Γ β (shiftedMark (β^2/4) K Y) α =
      physicalF Γ β (shiftedMark (β^2/4) K Y))
    (h : RayClock β H Y 1) (l : RayClock β B ((2/β^2) • K) M)
    (floor : ∀ t, z.val ≤ H t)
    (sm : (∫ t in 0..β,C t)*(∫ t in 0..β,B t) < (1-(∫ t in 0..β,C t))^2) :
    let χ := ∫ t in 0..β,C t
    let b := ∫ t in 0..β,B t
    let d := ∫ t in 0..β,max 0 (H t-z.val-C t)
    let pEx := ∫ t in 0..β,max 0 (H t-z.val+B t-C t)
    let U := χ/(1-χ*pEx)
    d ≤ χ*b/(1-χ) ∧ 0 ≤ U ∧ U < 1 ∧
      (∀ y, β*deriv (printedTerminalMean Γ β (shiftedMark (β^2/4) K Y) z.val) y ≤ U) ∧
      z.val = 0 := by
  intro χ b d pEx U
  let X := shiftedMark (β^2/4) K Y
  let R := fun t => H t-z.val
  let J := r102PhysicalMarkedResidualField hb K Y z.val
  have χ0 : 0 ≤ χ := intervalIntegral.integral_nonneg hb.le (fun t _ => (ref.bound t).1)
  have b0 : 0 ≤ b := intervalIntegral.integral_nonneg hb.le (fun t _ => (l.bound t).1)
  have d0 : 0 ≤ d := intervalIntegral.integral_nonneg hb.le (fun _ _ => le_max_left _ _)
  obtain ⟨η,a⟩ := construct_forward hg.le hb X α
  have r := ray_minus_top hb h (p.2.1 z p.1).1 floor
  have j := ray_plus r l
  have sym := ray_sym_diff j ref
  have atch := ray_physical_bias hg.le hb opt p a price h l floor
  let μ := Measure.map (fun y : ℝ => y/β) (η z.val).toMeasure
  let _ : IsProbabilityMeasure μ := ((Measure.isProbabilityMeasure_map_iff (show Measurable (fun y : ℝ => y/β) from measurable_id.div_const _).aemeasurable).2 inferInstance)
  have m := r102_original_AE_right_physical_scalar_step hg hb χ0 (μ:=μ) ref.meas
    r.meas l.meas ref.period r.period l.period ref.bound r.bound l.bound j.dyad ref.dyad
    sym le_rfl base atch
  have aR := (r102_actual_marked_literal_residual_mass hg.le hb h.period h.dyad opt p a price).2
  obtain ⟨tP,pP,hP⟩ := ray_positive_geometry hb (ray_tame ref) (ray_tame r) (ray_tame l)
    ref.period r.period l.period (fun t => (l.bound t).1)
  have e : r102CircleDyad β (fun t => max 0 (R t+B t-C t)) =ᵐ[clock2]
      fun v => max 0 (J v-D v) := by
    filter_upwards [j.dyad,ref.dyad] with v f k
    exact congrArg₂ (max : ℝ → ℝ → ℝ) rfl (congrArg₂ (·-·) f k)
  have one (y : ℝ) := ray_current_algebra χ0 χ1 b0 sm d0 aR m hP
    (ray_one_bias hg hb (ray_tame ref) ref.period tP pP (ray_nonneg j) (ray_nonneg ref)
      sym e base (y/β))
  obtain ⟨bd,lo,hi,_⟩ := one 0
  have slope (y : ℝ) : β * deriv (printedTerminalMean Γ β X z.val) y ≤ U := by
    have k : r102OrdinaryMark β J = X-(β^2*z.val/2) • probeMark hb 0 := by
      rw [r102_residual_field_corrected_mark,smul_smul,
        show β^2/2*z.val=β^2*z.val/2 by ring]
    rw [actual_terminal_deriv_connected hg.le hb X z.val y,←k]
    exact (one y).2.2.2
  exact ⟨bd,lo,hi,slope,selected_strict_zero hg.le hb p (actual_heat_flow a p)
    (forward_minimizer a p price.le) lo hi slope⟩



theorem ray_excess (tC : Tame C) (tH : Tame H)
    (pC : Function.Periodic C β) (pH : Function.Periodic H β) :
    Tame (fun t => max 0 (C t-H t)) ∧ Function.Periodic (fun t => max 0 (C t-H t)) β := by
  obtain ⟨m,k,h⟩ := tame_sub tC tH
  exact ⟨⟨measurable_const.max m,k,fun t => by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le ((abs_nonneg _).trans (h t)) ((le_abs_self _).trans (h t))⟩,
    fun t => by simp only [pC t,pH t]⟩

theorem ray_terminal_at_zero (hg : 0 < Γ) (hb : 0 < β)
    (opt : Y ∈ optimizerSet β (physicalF Γ β) K)
    (p : AdmissibleTop hb Y α z)
    (price : continuumPrice Γ β (shiftedMark (β^2/4) K Y) α =
      physicalF Γ β (shiftedMark (β^2/4) K Y))
    (h : RayClock β H Y 1) (l : RayClock β B ((2/β^2) • K) M)
    (e : z.val = 0) :
    (∫ t in 0..β,H t) ≤ 1 ∧
    r102RingCov Γ β (r102OrdinaryMark β (Y+(2/β^2) • K)) =ᵐ[clock2] r102CircleDyad β H := by
  obtain ⟨η,a⟩ := construct_forward hg.le hb (shiftedMark (β^2/4) K Y) α
  have m := (r102_actual_marked_literal_residual_mass hg.le hb h.period h.dyad opt p a price).2
  have j := ray_plus (ray_minus_top hb h (p.2.1 z p.1).1 (by rw [e]; exact fun t => (h.bound t).1)) l
  have k := r102_actual_periodic_marked_contact_terminal_AE hg.le hb opt p a price
    (ray_tame j) j.period j.dyad
  refine ⟨by simpa only [e,sub_zero] using m,?_⟩
  filter_upwards [k,h.dyad,ae_clock] with v hv hd hv'
  rw [e,forward_initial a,integral_dirac,zero_div,r102PhysicalMarkedResidualField,zero_smul,
    sub_zero,sub_zero,r102_ring_zero_bias_connected hg hb _ hv'.1 hv'.2] at hv
  exact hv.trans hd.symm

/-- Reverse zero-bias comparison uses the larger interaction H+B as reference
and its true uncentered response H. -/
theorem ray_reverse_current (hg : 0 < Γ) (hb : 0 < β)
    (ref : RayClock β C D 1)
    (base : r102RingCov Γ β (r102OrdinaryMark β D) =ᵐ[clock2] r102CircleDyad β C)
    (χ1 : (∫ t in 0..β,C t) < 1)
    (h : RayClock β H Y 1) (l : RayClock β B L M)
    (a1 : (∫ t in 0..β,H t) ≤ 1)
    (attached : r102RingCov Γ β (r102OrdinaryMark β (Y+L)) =ᵐ[clock2] r102CircleDyad β H) :
    (∫ t in 0..β,max 0 (C t-H t)) = 0 := by
  let P := fun t => max 0 (C t-(H t+B t))
  let E := fun t => max 0 (C t-H t)
  let J := Y+L
  let V := r102RingConnected Γ β 0 (r102OrdinaryMark β D)
  let A := r102CircleDyad β H
  let W := r102CircleDyad β P
  let U := r102CircleDyad β C
  have j := ray_plus h l
  obtain ⟨tP,pP⟩ := ray_excess (ray_tame ref) (ray_tame j) ref.period j.period
  obtain ⟨tE,pE⟩ := ray_excess (ray_tame ref) (ray_tame h) ref.period h.period
  have eq : W =ᵐ[clock2] fun v => max 0 (D v-J v) := by
    filter_upwards [ref.dyad,j.dyad] with v f g
    exact congrArg₂ (max : ℝ → ℝ → ℝ) rfl (congrArg₂ (·-·) f g)
  have cmp := ray_bias_current hg hb (ray_nonneg ref) (ray_nonneg j)
    (ray_sym_diff ref j) eq attached 0
  have k : V =ᵐ[clock2] U := by
    filter_upwards [ae_clock,base] with v b x
    exact (r102_ring_zero_bias_connected hg hb _ b.1 b.2).trans x
  have rk := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ:=clock) (ν:=clock)).quasiMeasurePreserving.ae k)
  have curr : ∀ᵐ v ∂clock2, U v-A v ≤ β^2*squareTriple clock A W U v := by
    filter_upwards [k,cmp,Measure.quasiMeasurePreserving_snd.ae rk] with v ve vc col
    rw [←ve]
    refine vc.trans_eq (congrArg (β^2 * ·) ?_)
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae col] with x hx
    exact congrArg ((A (v.1,x.1)*W x)*·) hx
  have b := (whole_clock_ordered_positive clock (dyad_tame (ray_tame h))
    (fun _ => (h.bound _).1) (dyad_tame tP).1 (tame_int (dyad_tame tP))
    (fun _ => le_max_left _ _) (dyad_tame (ray_tame ref)) (fun _ => (ref.bound _).1)
    (sq_nonneg β) (ray_column_mass hb h.period) (ray_column_mass hb pP) curr).1
  let d := ∫ t in 0..β,E t
  let a := ∫ t in 0..β,H t
  let χ := ∫ t in 0..β,C t
  let g := ∫ t in 0..β,P t
  have gp : g ≤ d := by
    unfold g d
    rw [←right_periodic_mass_prod hb tP pP,←right_periodic_mass_prod hb tE pE]
    apply mul_le_mul_of_nonneg_left _ hb.le
    apply integral_mono (tame_int (dyad_tame tP)) (tame_int (dyad_tame tE))
    exact fun v => max_le_max le_rfl
      (sub_le_sub_left (le_add_of_nonneg_right (l.bound _).1) _)
  have e : d ≤ a*g*χ := by
    calc
      d = β*(∫ x,r102CircleDyad β E x ∂clock2) := (right_periodic_mass_prod hb tE pE).symm
      _ ≤ β*(β^2*(a/β*(g/β)*(∫ x,U x ∂clock2))) := mul_le_mul_of_nonneg_left b hb.le
      _ = a*g*(β*(∫ x,U x ∂clock2)) := by field_simp
      _ = a*g*χ := by rw [right_periodic_mass_prod hb (ray_tame ref) ref.period]
  have χ0 : 0 ≤ χ := intervalIntegral.integral_nonneg hb.le (fun t _ => (ref.bound t).1)
  have g0 : 0 ≤ g := intervalIntegral.integral_nonneg hb.le (fun _ _ => le_max_left _ _)
  have f := e.trans (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left g0 a1).trans gp) χ0)
  exact le_antisymm (le_of_not_gt (fun hd => (mul_lt_of_lt_one_right hd χ1).not_ge f)) (g0.trans gp)

-- REPORTS
end SK
end
end

/- Source module SKRayAdmissible -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000
variable {Γ β w u ε δ r c : ℝ} {K D Y : Kern} {n : ℕ} {hb : 0 < β}
open ActualTerminal ScalarCascade
variable {χ b M : ℝ} {C H R B P : ℝ → ℝ} {L J : Kern}
variable {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
  {η : ℝ → ProbabilityMeasure ℝ}
theorem ray_rank_add (v c : ClockVector) :
    clockRank (v+c) (v+c) = clockRank v v + clockRank v c + clockRank c v + clockRank c c := by
  apply Lp.ext
  filter_upwards [(separated_mem (v+c) (v+c)).coeFn_toLp,
    (separated_mem v v).coeFn_toLp,(separated_mem v c).coeFn_toLp,
    (separated_mem c v).coeFn_toLp,(separated_mem c c).coeFn_toLp,
    Lp.coeFn_add (clockRank v v) (clockRank v c),
    Lp.coeFn_add (clockRank v v+clockRank v c) (clockRank c v),
    Lp.coeFn_add (clockRank v v+clockRank v c+clockRank c v) (clockRank c c),
    Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add v c),
    Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add v c)]
    with x a b d e f g i j k l
  rw [j]
  simp only [Pi.add_apply,i,g]
  simp only [clockRank,a,b,d,e,f,separableTest,k,l,Pi.add_apply]
  ring

/- SKR102ActualMarkedMeanPSD, with the Pass16 contact_positive proof. -/
private def constantClock (a : ℝ) : ClockVector := (memLp_const (μ:=clock) (p:=2) a).toLp _

private theorem constantClock_apply (a : ℝ) : (fun t => constantClock a t) =ᵐ[clock] fun _=>a :=
  (memLp_const (μ:=clock) (p:=2) a).coeFn_toLp

private theorem constantClock_mean (a : ℝ) : (∫ t,constantClock a t ∂clock)=a := by
  rw [integral_congr_ae (constantClock_apply a),MeasureTheory.integral_const,probReal_univ,one_smul]

private theorem stationary_clock_rank_const {β : ℝ} (hb : 0<β) {H : ℝ→ℝ}
    (mH : Measurable H) (pH : Function.Periodic H β) (bH : ∀ t, |H t|≤1)
    {Y : Kern} (hY : r102CircleDyad β H =ᵐ[clock2] Y) (u : ClockVector) (a : ℝ) :
    inner ℝ (clockRank u (constantClock a)) Y =
      (∫ t,u t ∂clock)*a*((∫ t in 0..β,H t)/β) := by
  let F := r102CircleDyad β H
  let G (v : ℝ×ℝ) := (u v.1*a)*F v
  have iU : Integrable (fun t=>u t) clock := (Lp.memLp u).integrable (by norm_num)
  have iV : Integrable (fun v : ℝ×ℝ => u v.1*a) clock2 :=
    iU.mul_prod (integrable_const a)
  have mU : Measurable (fun t=>u t) := (Lp.stronglyMeasurable u).measurable
  have mG : Measurable G := ((mU.comp measurable_fst).mul_const a).mul (r102_circle_dyad_meas mH)
  have iG : Integrable G clock2 := iV.mono mG.aestronglyMeasurable (Eventually.of_forall fun v => by
    change ‖u v.1*a*F v‖≤‖u v.1*a‖
    rw [norm_mul,Real.norm_eq_abs (F v)]
    exact mul_le_of_le_one_right (norm_nonneg _) (bH _))
  have eval : inner ℝ (clockRank u (constantClock a)) Y = ∫ v,G v ∂clock2 := by
    rw [L2.inner_def]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [(separated_mem u (constantClock a)).coeFn_toLp,
      Measure.quasiMeasurePreserving_snd.ae (constantClock_apply a),hY] with v hv ha hy
    change clockRank u (constantClock a) v=separableTest u (constantClock a) v at hv
    rw [Real.inner_apply,hv,← hy]
    unfold separableTest G F
    rw [ha]
  rw [eval,show clock2 = clock.prod clock from rfl,integral_prod _ iG]
  have row (s : ℝ) : (∫ t,G (s,t) ∂clock) = (u s*a)*((∫ t in 0..β,H t)/β) := by
    rw [show (fun t => G (s,t))=(fun t=>(u s*a)*F (s,t)) from rfl,
      MeasureTheory.integral_const_mul]
    congr 1
    exact (eq_div_iff hb.ne').2 (by simpa only [F,mul_comm] using r102_circle_row_mass hb pH s)
  simp_rw [row]
  rw [MeasureTheory.integral_mul_const,MeasureTheory.integral_mul_const]

/-- For a stationary physical optimizer, subtracting a scalar clock
component no bigger than its ordinary normalized mean preserves PSD.
This is not an entrywise-positivity assertion. Only the constant
clock direction changes: separate u = (u−mean u) + mean u. -/
theorem r102_stationary_residual_PSD_of_mean {β q : ℝ} (hb : 0<β) {H : ℝ→ℝ}
    (mH : Measurable H) (pH : Function.Periodic H β) (bH : ∀ t, |H t|≤1)
    {Y : Kern} (hY : r102CircleDyad β H =ᵐ[clock2] Y) (pY : positiveClock Y)
    (qm : q≤(∫ t in 0..β,H t)/β) :
    positiveClock (Y-q • probeMark hb 0) := by
  constructor
  · intro u v
    rw [inner_sub_right,inner_sub_right,pY.1,real_inner_smul_right,real_inner_smul_right,
      static_projector,static_projector,mul_comm (∫ t,u t ∂clock)]
  · intro u
    let m := ∫ t,u t ∂clock
    let c := constantClock m
    let v := u-c
    have E : u=v+c := by dsimp [v]; abel
    have cmean : (∫ t,c t ∂clock)=m := constantClock_mean m
    have vzero : (∫ t,v t ∂clock)=0 := by
      have iu : Integrable (fun t=>u t) clock := (Lp.memLp u).integrable (by norm_num)
      have ic : Integrable (fun t=>c t) clock := (Lp.memLp c).integrable (by norm_num)
      change (∫ t,(u-c : ClockVector) t ∂clock)=0
      rw [MeasureTheory.integral_congr_ae (Lp.coeFn_sub u c)]
      change (∫ t,u t-c t ∂clock)=0
      rw [MeasureTheory.integral_sub iu ic,cmean]
      exact sub_self _
    have vC := stationary_clock_rank_const hb mH pH bH hY v m
    have cC := stationary_clock_rank_const hb mH pH bH hY c m
    change inner ℝ (clockRank v c) Y=_ at vC
    change inner ℝ (clockRank c c) Y=_ at cC
    rw [vzero,zero_mul,zero_mul] at vC
    rw [cmean] at cC
    have hForm : inner ℝ (clockRank u u) Y =
        inner ℝ (clockRank v v) Y+m*m*((∫ t in 0..β,H t)/β) := by
      rw [E,ray_rank_add,inner_add_left,inner_add_left,inner_add_left,
        pY.1 c v,vC,cC,add_zero,add_zero]
    rw [inner_sub_right,real_inner_smul_right,static_projector,hForm]
    change 0 ≤ inner ℝ (clockRank v v) Y+m*m*((∫ t in 0..β,H t)/β)-q*(m*m)
    have h := mul_le_mul_of_nonneg_left qm (mul_self_nonneg m)
    rw [mul_comm (m*m) q] at h
    linarith only [pY.2 v,h]

theorem r102_marked_contact_admissible_from_stationary_mean {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {K Y : Kern} {H : ℝ→ℝ} {α : Measure ↥Band} {z : ↥Band}
    (opt : Y ∈ optimizerSet β (physicalF Γ β) K)
    (mH : Measurable H) (pH : Function.Periodic H β) (bH : ∀ t, |H t|≤1)
    (hY : r102CircleDyad β H =ᵐ[clock2] Y)
    (top : z∈α.support) (supported : ∀ y∈α.support, 0≤y.val ∧ y.val≤z.val)
    (qm : z.val≤(∫ t in 0..β,H t)/β) :
    AdmissibleTop hb Y α z := by
  have pY := contact_positive hg hb opt
  refine ⟨top,supported,r102_stationary_residual_PSD_of_mean hb mH pH bH hY pY qm⟩

omit [IsProbabilityMeasure α] in
theorem ray_admissible (hg : 0 ≤ Γ) (hb : 0 < β)
    (opt : Y ∈ optimizerSet β (physicalF Γ β) K) (h : RayClock β H Y 1)
    (top : z ∈ α.support) (sup : ∀ y ∈ α.support, 0 ≤ y.val ∧ y.val ≤ z.val)
    (floor : ∀ t, z.val ≤ H t) : AdmissibleTop hb Y α z := by
  apply r102_marked_contact_admissible_from_stationary_mean hg hb opt h.meas h.period
    (fun t => (abs_of_nonneg (h.bound t).1).trans_le (h.bound t).2) h.dyad top sup
  rw [←ray_column_mass hb h.period 0]
  have k := integral_mono (μ:=clock) (integrable_const z.val)
    (tame_int (show Tame (fun t => r102CircleDyad β H (t,0)) from
      ⟨(r102_circle_dyad_meas h.meas).comp (measurable_id.prodMk measurable_const),1,
        fun _ => (abs_of_nonneg (h.bound _).1).trans_le (h.bound _).2⟩)) (fun t => floor _)
  simpa only [integral_const,probReal_univ,one_smul] using k

-- REPORTS
end SK
end
end

/- Source module SKRayBound -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000
variable {Γ β w u ε δ r c : ℝ} {K D Y : Kern} {n : ℕ} {hb : 0 < β}
open ActualTerminal ScalarCascade
variable {χ b M : ℝ} {C H R B P : ℝ → ℝ} {L J : Kern}
variable {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
  {η : ℝ → ProbabilityMeasure ℝ}

theorem ray_norm_sq (hb : 0 < β) (ref : RayClock β C D 1) (h : RayClock β H Y 1)
    (e : (∫ t in 0..β,max 0 (C t-H t)) = 0) :
    β*‖Y-D‖^2 ≤ ∫ t in 0..β,max 0 (H t-C t) := by
  let P := fun t => max 0 (H t-C t)
  let N := fun t => max 0 (C t-H t)
  obtain ⟨p,pp⟩ := ray_excess (ray_tame h) (ray_tame ref) h.period ref.period
  obtain ⟨q,pq⟩ := ray_excess (ray_tame ref) (ray_tame h) ref.period h.period
  have ip : Integrable (r102CircleDyad β P) clock2 := tame_int (dyad_tame p)
  have iq : Integrable (r102CircleDyad β N) clock2 := tame_int (dyad_tame q)
  have i := (Lp.memLp (Y-D)).integrable_mul (Lp.memLp (Y-D))
  have f : ‖Y-D‖^2 ≤ (∫ v,r102CircleDyad β P v ∂clock2) +
      (∫ v,r102CircleDyad β N v ∂clock2) := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def,←integral_add ip iq]
    simp only [Real.inner_apply]
    apply integral_mono_ae i (ip.add iq)
    filter_upwards [ref.dyad,h.dyad,Lp.coeFn_sub Y D] with v vD vY r
    change (Y-D : Kern) v = Y v-D v at r
    change (Y-D : Kern) v * (Y-D : Kern) v ≤ _
    rw [r,←vD,←vY]
    let t := β*(v.1-v.2)
    change (H t-C t)*(H t-C t) ≤ max 0 (H t-C t)+max 0 (C t-H t)
    rcases le_total (C t) (H t) with a|a
    · exact (mul_le_of_le_one_right (sub_nonneg.mpr a)
        (by linarith [(h.bound t).2,(ref.bound t).1])).trans
        ((le_max_right _ _).trans (le_add_of_nonneg_right (le_max_left _ _)))
    · rw [show (H t-C t)*(H t-C t)=(C t-H t)*(C t-H t) by ring]
      exact (mul_le_of_le_one_right (sub_nonneg.mpr a)
        (by linarith [(ref.bound t).2,(h.bound t).1])).trans
        ((le_max_right _ _).trans (le_add_of_nonneg_left (le_max_left _ _)))
  have k := mul_le_mul_of_nonneg_left f hb.le
  rw [mul_add,right_periodic_mass_prod hb p pp,right_periodic_mass_prod hb q pq,e,add_zero] at k
  exact k

/-- Contents required at a generic physical volume limit. No current,
forward process, susceptibility, slope or limiting selection in this predicate. -/
def RayMarkedCenter (Γ : ℝ) (_hb : 0 < β) (K Y : Kern) : Prop :=
  ∃ (H : ℝ → ℝ) (ν : ProbabilityMeasure ↥Band) (z : ↥Band),
    RayClock β H Y 1 ∧ z ∈ ν.toMeasure.support ∧
    (∀ y ∈ ν.toMeasure.support, 0 ≤ y.val ∧ y.val ≤ z.val) ∧
    continuumPrice Γ β (shiftedMark (β^2/4) K Y) ν.toMeasure =
      physicalF Γ β (shiftedMark (β^2/4) K Y) ∧
    ∀ t, z.val ≤ H t

theorem ray_total_mark_bound (hg : 0 < Γ) (hb : 0 < β)
    (ref : RayClock β C D 1)
    (base : r102RingCov Γ β (r102OrdinaryMark β D) =ᵐ[clock2] r102CircleDyad β C)
    (χ1 : (∫ t in 0..β,C t) < 1)
    (opt : Y ∈ optimizerSet β (physicalF Γ β) K)
    (center : RayMarkedCenter Γ hb K Y)
    (l : RayClock β B ((2/β^2) • K) M)
    (sm : (∫ t in 0..β,C t)*(∫ t in 0..β,B t) < (1-(∫ t in 0..β,C t))^2) :
    let χ := ∫ t in 0..β,C t
    let b := ∫ t in 0..β,B t
    β * ‖Y-D‖^2 ≤ χ*b/(1-χ) := by
  intro χ b
  obtain ⟨H,ν,z,h,t,s,price,floor⟩ := center
  have p := ray_admissible hg.le hb opt h t s floor
  obtain ⟨d,_,_,_,e⟩ := ray_same_law_slope hg hb ref base χ1 opt p price h l floor sm
  obtain ⟨a1,att⟩ := ray_terminal_at_zero hg hb opt p price h l e
  have rev := ray_reverse_current hg hb ref base χ1 h l a1 att
  simp only [e,sub_zero] at d
  exact (ray_norm_sq hb ref h rev).trans d

-- REPORTS
end SK
end
end

/- Source module SKRayHarmonic -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000
variable {Γ β w u ε δ r c : ℝ} {K D Y : Kern} {n : ℕ} {hb : 0 < β}
open ActualTerminal ScalarCascade
variable {χ b M : ℝ} {C H R B P : ℝ → ℝ} {L J : Kern}
variable {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
  {η : ℝ → ProbabilityMeasure ℝ}

def rayOsc (β w t : ℝ) := thermal β (β*Int.fract (t/β)) |w|

theorem ray_osc_even (β w : ℝ) : Function.Even (rayOsc β w) := by
  intro t
  unfold rayOsc
  rw [neg_div]
  by_cases e : Int.fract (t/β) = 0
  · rw [Int.fract_neg_eq_zero.mpr e,e]
  rw [Int.fract_neg e, mul_sub,mul_one]
  unfold thermal
  rw [sub_sub_cancel,add_comm (Real.exp _)]

theorem ray_osc_literal (hb : 0 < β) (w t : ℝ) (ht : |t| ≤ β) :
    rayOsc β w t = thermal β |t| |w| := by
  have h : rayOsc β w t = rayOsc β w |t| := by
    rcases le_total 0 t with a|a
    · rw [abs_of_nonneg a]
    rw [abs_of_nonpos a,ray_osc_even β w t]
  rw [h,rayOsc]
  rcases ht.eq_or_lt with e|e
  · rw [e,div_self hb.ne',Int.fract_one,mul_zero]
    simp only [thermal,sub_zero,sub_self,neg_zero,zero_mul,Real.exp_zero]
    rw [add_comm (1:ℝ)]
  rw [Int.fract_eq_self.mpr ⟨div_nonneg (abs_nonneg _) hb.le,(div_lt_one hb).mpr e⟩,
    mul_div_cancel₀ _ hb.ne']

theorem ray_osc_atom (hb : 0 < β) (w : ℝ) :
    RayClock β (rayOsc β w) (probeMark hb w) 1 := by
  constructor
  · have m : Measurable (fun t : ℝ => β*Int.fract (t/β)) :=
      measurable_const.mul (measurable_id.div_const β).fract
    unfold rayOsc thermal
    exact ((m.neg.mul_const _).exp.add
      (((measurable_const.sub m).neg.mul_const _).exp)).div_const _
  · intro t
    simp only [rayOsc,add_div,div_self hb.ne',Int.fract_add_one]
  · exact ray_osc_even β w
  · intro t
    exact thermal_unit hb ⟨mul_nonneg hb.le (Int.fract_nonneg _),
      mul_le_of_le_one_right hb.le (Int.fract_lt_one _).le⟩ (abs_nonneg _)
  · filter_upwards [ae_clock,(osc_mem hb w).coeFn_toLp] with v e k
    apply Eq.trans _ k.symm
    rw [r102CircleDyad,mul_sub,ray_osc_literal hb _ _
      (time_gap (clock_duration hb e.1) (clock_duration hb e.2)).2]
    rfl

theorem ray_scaled (h : RayClock β H D M) (hu : 0 ≤ u) :
    RayClock β (fun t => u*H t) (u • D) (u*M) := by
  refine ⟨h.meas.const_mul _,fun t => by simp only [h.period t],
    fun t => by simp only [h.even t],fun t =>
      ⟨mul_nonneg hu (h.bound t).1,mul_le_mul_of_nonneg_left (h.bound t).2 hu⟩,?_⟩
  filter_upwards [h.dyad,Lp.coeFn_smul u D] with x e k
  exact (congrArg (u*·) e).trans k.symm

/-- No truncation of the countably many generic strengths. -/
theorem ray_auxiliary_clock (hb : 0 < β) (hl : PositiveHarmonics hb ε L) :
    ∃ B, RayClock β B L ε := by
  obtain ⟨_,w,a,ha,s,small,e⟩ := hl
  let F (i : ℕ) := fun t => a i*rayOsc β (w i) t
  let G (i : ℕ) := a i • probeMark hb (w i)
  have A (i : ℕ) : RayClock β (F i) (G i) (a i) := by
    simpa only [mul_one] using ray_scaled (ray_osc_atom hb (w i)) (ha i).2.le
  have S (t : ℝ) : Summable (fun i => F i t) :=
    Summable.of_nonneg_of_le (fun i => ((A i).bound t).1) (fun i => ((A i).bound t).2) s
  refine ⟨fun t => ∑' i, F i t,Measurable.tsum (fun i => (A i).meas),?_,?_,?_,?_⟩
  · intro t
    exact tsum_congr fun i => (A i).period t
  · intro t
    exact tsum_congr fun i => (A i).even t
  · intro t
    exact ⟨tsum_nonneg (fun i => ((A i).bound t).1),
      ((S t).tsum_le_tsum (fun i => ((A i).bound t).2) s).trans small.le⟩
  obtain ⟨n,m,lim⟩ := (tendstoInMeasure_of_tendsto_Lp e.tendsto_sum_nat).exists_seq_tendsto_ae
  filter_upwards [lim,ae_all_iff.mpr (fun i => (A i).dyad),
    ae_all_iff.mpr (fun k => Lp.coeFn_fun_finsetSum (Finset.range k) G)] with v hv vu vv
  have q := (S (β*(v.1-v.2))).hasSum.tendsto_sum_nat.comp m.tendsto_atTop
  apply tendsto_nhds_unique q
  apply hv.congr
  intro k
  exact (vv (n k)).trans (Finset.sum_congr rfl fun i _ => (vu i).symm)

theorem ray_total_clock (hb : 0 < β) (w : ℝ) (hu : 0 ≤ u)
    (hl : PositiveHarmonics hb ε L) :
    ∃ B, RayClock β B ((2/β^2) • (u • probeMark hb w + L)) (2/β^2*(u+ε)) := by
  obtain ⟨F,f⟩ := ray_auxiliary_clock hb hl
  have r := ray_plus (ray_scaled (ray_osc_atom hb w) hu) f
  rw [mul_one] at r
  exact ⟨_,ray_scaled r (by positivity : 0 ≤ 2/β^2)⟩

theorem ray_mass_cap (hb : 0 < β) (h : RayClock β B K M) :
    (∫ t in 0..β,B t) ≤ β*M := by
  rw [←right_periodic_mass_prod hb (ray_tame h) h.period]
  apply mul_le_mul_of_nonneg_left _ hb.le
  exact (integral_mono (tame_int (dyad_tame (ray_tame h))) (integrable_const M)
    (fun _ => (h.bound _).2)).trans_eq (by simp)

-- REPORTS
end SK
end
end

/- Source module SKRayFixed -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000
variable {Γ β w u ε δ r c : ℝ} {K D Y : Kern} {n : ℕ} {hb : 0 < β}
open ActualTerminal ScalarCascade
variable {χ b M : ℝ} {C H R B P : ℝ → ℝ} {L J : Kern}
variable {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
  {η : ℝ → ProbabilityMeasure ℝ}

/-- The still needed physical input. One center at arbitrarily small
auxiliary strength suffices for each small positive base strength. -/
def RayAttachment (Γ : ℝ) (hb : 0 < β) : Prop :=
  ∀ w : ℝ, 0 < w → ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ ε : ℝ, 0 < ε →
    ∃ L, PositiveHarmonics hb ε L ∧
      ∃ Y ∈ optimizerSet β (physicalF Γ β) (u • probeMark hb w + L),
        RayMarkedCenter Γ hb (u • probeMark hb w + L) Y

/-- Adapter for a physical identification at marks with common probe readings.
A distinguished representative of the generic face suffices. -/
theorem ray_attachment_of_common (hg : 0 < Γ) (hb : 0 < β)
    (g : ∀ w : ℝ, 0 < w → ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ᶠ e : ℝ in 𝓝[>] 0,
      ∀ L, PositiveHarmonics hb e L →
      CommonProbes β (physicalF Γ β) (u • probeMark hb w+L) →
        ∃ Y ∈ optimizerSet β (physicalF Γ β) (u • probeMark hb w+L),
          RayMarkedCenter Γ hb (u • probeMark hb w+L) Y) : RayAttachment Γ hb := by
  intro w hw
  filter_upwards [g w hw] with u hu
  intro ε he
  obtain ⟨_,_,L,Y,_,_,a,_⟩ := harmonic_lift hg.le hb (physicalF_exact hg.le hb) (u • probeMark hb w)
  have t : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun _ => show (0:ℝ) < _ by positivity⟩
  obtain ⟨n,v,b⟩ := ((t.eventually hu).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he))).exists
  obtain ⟨p,c,_⟩ := a n
  obtain ⟨r,w',a',i,j,k,f⟩ := p
  exact ⟨L n,⟨r.trans b,w',a',i,j,k.trans b,f⟩,v _ (a n).1 c⟩

/-- First take the full volume limit at each sum of probes. Only the
auxiliary strengths now vanish. The named u stays fixed. -/
theorem ray_fixed_positive (hg : 0 < Γ) (hb : 0 < β)
    (ref : RayClock β C D 1)
    (base : r102RingCov Γ β (r102OrdinaryMark β D) =ᵐ[clock2] r102CircleDyad β C)
    (χ1 : (∫ t in 0..β,C t) < 1)
    (hu : 0 < u)
    (att : ∀ ε : ℝ, 0 < ε → ∃ L, PositiveHarmonics hb ε L ∧
      ∃ Y ∈ optimizerSet β (physicalF Γ β) (u • probeMark hb w + L),
        RayMarkedCenter Γ hb (u • probeMark hb w + L) Y)
    (small : (∫ t in 0..β,C t) * (β*(2/β^2*u)) < (1-(∫ t in 0..β,C t))^2) :
    let χ := ∫ t in 0..β,C t
    ∃ Y ∈ optimizerSet β (physicalF Γ β) (u • probeMark hb w),
      β*‖Y-D‖^2 ≤ χ*(β*(2/β^2*u))/(1-χ) := by
  intro χ
  have χ0 : 0 ≤ χ := intervalIntegral.integral_nonneg hb.le (fun t _ => (ref.bound t).1)
  let e := fun j : ℕ => 1/((j:ℝ)+1)
  have t : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose L a Y d g using fun j => (show ∃ L, PositiveHarmonics hb (e j) L ∧
      ∃ Y ∈ optimizerSet β (physicalF Γ β) (u • probeMark hb w + L),
        RayMarkedCenter Γ hb (u • probeMark hb w + L) Y from att (e j) (by unfold e; positivity))
  have l : Tendsto L atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds t (fun _ => norm_nonneg _) (fun j => (a j).1.le))
  have k : Tendsto (fun j => u • probeMark hb w + L j) atTop (𝓝 (u • probeMark hb w)) := by
    simpa using l.const_add (u • probeMark hb w)
  obtain ⟨A,φ,m,p,y⟩ := perturbed_subseq hg.le hb (physicalF_exact hg.le hb) k d
  let b := fun j => χ*(β*(2/β^2*(u+e j)))
  have v : Tendsto b atTop (𝓝 (χ*(β*(2/β^2*u)))) := by
    simpa only [add_zero] using (((t.const_add u).const_mul (2/β^2)).const_mul β).const_mul χ
  have bound : ∀ᶠ j in atTop, β*‖Y j-D‖^2 ≤ b j/(1-χ) := by
    filter_upwards [v.eventually (gt_mem_nhds small)] with j hj
    obtain ⟨B,r⟩ := ray_total_clock hb w hu.le (a j)
    have q := mul_le_mul_of_nonneg_left (ray_mass_cap hb r) χ0
    exact (ray_total_mark_bound hg hb ref base χ1 (d j) (g j) r (q.trans_lt hj)).trans
      (div_le_div_of_nonneg_right q (sub_nonneg.mpr χ1.le))
  exact ⟨A,y,le_of_tendsto_of_tendsto (((p.sub_const D).norm.pow 2).const_mul β)
    ((v.div_const (1-χ)).comp m.tendsto_atTop) (m.tendsto_atTop.eventually bound)⟩

-- REPORTS
end SK
end
end

/- Source module SKRayRight -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000
variable {Γ β w u ε δ r c : ℝ} {K D Y : Kern} {n : ℕ} {hb : 0 < β}
open ActualTerminal ScalarCascade
variable {χ b M : ℝ} {C H R B P : ℝ → ℝ} {L J : Kern}
variable {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
  {η : ℝ → ProbabilityMeasure ℝ}

/-- A choice of original single-probe centers tending in norm to the
same fixed circle. The volume limit precedes both small-strength limits. -/
theorem ray_positive_selection (hg : 0 < Γ) (hb : 0 < β)
    (ref : RayClock β C D 1)
    (base : r102RingCov Γ β (r102OrdinaryMark β D) =ᵐ[clock2] r102CircleDyad β C)
    (χ1 : (∫ t in 0..β,C t) < 1)
    (att : RayAttachment Γ hb) (hw : 0 < w) :
    ∃ ρ : ℝ → Kern, Tendsto ρ (𝓝[>] 0) (𝓝 D) ∧
      ∀ᶠ u : ℝ in 𝓝[>] 0, ρ u ∈ optimizerSet β (physicalF Γ β) (u • probeMark hb w) ∧
        β*‖ρ u-D‖^2 ≤ (∫ t in 0..β,C t)*(β*(2/β^2*u))/(1-(∫ t in 0..β,C t)) := by
  let χ := ∫ t in 0..β,C t
  let A := fun u : ℝ => χ*(β*(2/β^2*u))
  have v : Tendsto A (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (((show Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul
        (2/β^2)).const_mul β).const_mul χ
  let Q := fun (u : ℝ) (Y : Kern) => Y ∈ optimizerSet β (physicalF Γ β) (u • probeMark hb w) ∧
    β*‖Y-D‖^2 ≤ A u/(1-χ)
  have a : ∀ᶠ u in 𝓝[>] (0:ℝ), ∃ Y, Q u Y := by
    filter_upwards [self_mem_nhdsWithin,att w hw,
      v.eventually (gt_mem_nhds (pow_pos (sub_pos.mpr χ1) 2))] with u hu h e
    exact ray_fixed_positive hg hb ref base χ1 hu h e
  classical
  let ρ := fun u => if g : ∃ Y, Q u Y then g.choose else D
  have p : ∀ᶠ u in 𝓝[>] (0:ℝ), Q u (ρ u) := by
    filter_upwards [a] with u h
    simpa only [ρ,dif_pos h] using h.choose_spec
  refine ⟨ρ,Metric.tendsto_nhds.mpr ?_,p⟩
  intro ε he
  have c : Tendsto (fun u => A u/(1-χ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_div] using v.div_const (1-χ)
  filter_upwards [p,c.eventually (gt_mem_nhds (mul_pos hb (pow_pos he 2)))] with u i j
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 he.le (lt_of_mul_lt_mul_left (i.2.trans_lt j) hb.le)

/-- Same-D two-sided pressure comparison at each fixed positive u. -/
theorem ray_pressure_sandwich (hg : 0 < Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (a : Y ∈ optimizerSet β (physicalF Γ β) (u • probeMark hb w)) :
    envelope β (physicalF Γ β) (u • probeMark hb w) - envelope β (physicalF Γ β) 0 ∈
      Icc (u*oscProbe β D w) (u*oscProbe β Y w) := by
  have f := physicalF_exact hg.le hb
  have l := contact_compare hg.le hb f (D:=D) (K:=0) d (u • probeMark hb w)
  have r := contact_compare hg.le hb f (D:=Y) (K:=u • probeMark hb w) a 0
  rw [zero_sub,inner_neg_right,real_inner_smul_right,probe_pair] at l
  rw [sub_zero,real_inner_smul_right,probe_pair] at r
  exact ⟨by linarith only [l],r⟩

/-- The final secant uses the original physical pressures, with one
fixed positive strength before the eventual volume quantifier. -/
theorem ray_secant_from_attachment (hg : 0 < Γ) (hb : 0 < β)
    (ref : RayClock β C D 1)
    (base : r102RingCov Γ β (r102OrdinaryMark β D) =ᵐ[clock2] r102CircleDyad β C)
    (χ1 : (∫ t in 0..β,C t) < 1)
    (att : RayAttachment Γ hb) : SecantUpper Γ hb D := by
  intro w hw δ hd
  obtain ⟨ρ,s,o⟩ := ray_positive_selection hg hb ref base χ1 att hw
  obtain ⟨u,hu,⟨y,_⟩,a⟩ :=
    (((show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin).and (o.and (s.eventually
      (Metric.ball_mem_nhds D (half_pos hd)))))).exists
  change 0 < u at hu
  have f := physicalF_exact hg.le hb
  have l := contact_compare hg.le hb f (D:=ρ u) (K:=u • probeMark hb w) y 0
  rw [sub_zero,real_inner_smul_right,probe_pair] at l
  have half : oscProbe β (ρ u) w ≤ oscProbe β D w + δ/2 := by
    have h := (probe_change hb (ρ u) D w).trans_lt (Metric.mem_ball.mp a)
    linarith only [(abs_lt.mp h).2]
  have e := l.trans_lt (mul_lt_mul_of_pos_left (half.trans_lt
    (add_lt_add_right (half_lt_self hd) _)) hu)
  exact ⟨u,hu,(((marked_pressure_limit hg.le hb f (u • probeMark hb w)).sub
    (marked_pressure_limit hg.le hb f 0)).eventually (gt_mem_nhds e)).mono fun _ h => h.le⟩

-- REPORTS
end SK
end
end

/- Source module SKRayMarked -/
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Set
open scoped Topology RealInnerProductSpace

namespace SK
open SKPressureContact

/-- The exact real-valued conjugate is lower semicontinuous in the
finite-limit case needed by the source: testing every fixed X before taking
the supremum also shows that the limit stays in the true effective domain. -/
theorem r102_conj_lsc_at_finite_limit {F : Kern→ℝ} {Y : Kern}
    (z : ℕ→effDom F) {c : ℝ}
    (hY : Tendsto (fun j=>(z j).val) atTop (𝓝 Y))
    (hc : Tendsto (fun j=>conj F (z j)) atTop (𝓝 c)) :
    ∃ h : Y∈effDom F,conj F ⟨Y,h⟩≤c := by
  have h (X : Kern) : inner ℝ X Y-F X≤c := by
    apply le_of_tendsto_of_tendsto
      ((tendsto_const_nhds (x:=X)).inner hY |>.sub_const (F X)) hc
    filter_upwards with j
    exact le_csSup (z j).property (Set.mem_range_self X)
  have hy : Y∈effDom F := by
    change BddAbove (dualValues F Y)
    refine ⟨c,?_⟩
    rintro _ ⟨X,rfl⟩
    exact h X
  refine ⟨hy,csSup_le (Set.range_nonempty _) ?_⟩
  rintro _ ⟨X,rfl⟩
  exact h X

private theorem r102_original_envelope_mark_converges {Γ β : ℝ}
    (hg : 0≤Γ) (hb : 0<β) {K : Kern} {Kj : ℕ→Kern}
    (hK : Tendsto Kj atTop (𝓝 K)) :
    Tendsto (fun j=>envelope β (physicalF Γ β) (Kj j)) atTop
      (𝓝 (envelope β (physicalF Γ β) K)) := by
  let F := physicalF Γ β
  let P := envelope β F K
  have h := physicalF_exact hg hb
  have q : Tendsto (fun j=>‖Kj j-K‖) atTop (𝓝 0) := by simpa using (hK.sub_const K).norm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using q.const_sub P) (by simpa using q.const_add P) (fun j=>?_) (fun j=>?_)
  · have k := envelope_lip hg hb h K (Kj j)
    rw [norm_sub_rev] at k
    change P-‖Kj j-K‖≤envelope β F (Kj j)
    linarith only [k]
  · have k := envelope_lip hg hb h (Kj j) K
    change envelope β F (Kj j)≤P+‖Kj j-K‖
    linarith only [k]

/-- R102 Ch4 and Ch6's fixed-u mark removal: take original thermodynamic
pressure FIRST at each genuine generic-mark maximizer. The strong
near-max compactness and finite conjugate lower semicontinuity
then give a genuine maximizing contact at the exact pure mark. -/
theorem r102_original_remove_generic_mark_fixed {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (K : Kern) {G V : ℕ→Kern}
    (hG : Tendsto G atTop (𝓝 0))
    (hOpt : ∀ j,V j∈optimizerSet β (physicalF Γ β) (K+G j)) :
    ∃ (Y : Kern) (φ : ℕ→ℕ), StrictMono φ ∧ Tendsto (V ∘ φ) atTop (𝓝 Y) ∧
      Y∈optimizerSet β (physicalF Γ β) K ∧
      ∃ z : effDom (physicalF Γ β),z.val=Y ∧
        dual (effDom (physicalF Γ β)) (conj (physicalF Γ β)) K (β^2/4) z =
          envelope β (physicalF Γ β) K := by
  let F := physicalF Γ β
  let P := envelope β F K
  let Kg := fun j=>K+G j
  let a := β^2/4
  have f := physicalF_exact hg hb
  have hKg : Tendsto Kg atTop (𝓝 K) := by simpa only [Kg,add_zero] using hG.const_add K
  have hp : Tendsto (fun j=>envelope β F (Kg j)) atTop (𝓝 P) :=
    r102_original_envelope_mark_converges hg hb hKg
  have norm0 : Tendsto (fun j=>‖Kg j-K‖) atTop (𝓝 0) := by simpa using (hKg.sub_const K).norm
  have near : Tendsto (fun j=>contactValue β F K (V j)) atTop (𝓝 P) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using hp.sub norm0) tendsto_const_nhds (fun j=>?_)
      (fun j=>le_ciSup (contact_bdd hg hb f K) (V j))
    have h := trial_lip hg hb f (Kg j) K (V j)
    have e : contactValue β F (Kg j) (V j)=envelope β F (Kg j) := hOpt j
    rw [e] at h
    linarith only [h]
  have compact := (maximizing_totallyBounded hg hb f near).closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨Y,_,φ,hφ,hY⟩ := compact.tendsto_subseq (x:=V) (fun j=>subset_closure (mem_range_self j))
  choose z rep opt using fun j=>(contact_iff_dual hg hb f (Kg j) (V j)).mp (hOpt j)
  have zY : Tendsto (fun j=>(z (φ j)).val) atTop (𝓝 Y) := by
    exact hY.congr (fun j=>(rep (φ j)).symm)
  have cEq (j : ℕ) : conj F (z j)=a*‖V j‖^2+inner ℝ (Kg j) (V j)-envelope β F (Kg j) := by
    have e := opt j
    unfold dual at e
    rw [rep j] at e
    change a*‖V j‖^2+inner ℝ (Kg j) (V j)-conj F (z j)=envelope β F (Kg j) at e
    linarith only [e]
  have zC : Tendsto (fun j=>conj F (z (φ j))) atTop
      (𝓝 (a*‖Y‖^2+inner ℝ K Y-P)) := by
    simp_rw [cEq]
    exact ((hY.norm.pow 2).const_mul a |>.add
      ((hKg.comp hφ.tendsto_atTop).inner hY)).sub (hp.comp hφ.tendsto_atTop)
  obtain ⟨yDom,lsc⟩ := r102_conj_lsc_at_finite_limit (fun j=>z (φ j)) zY zC
  let y : effDom F := ⟨Y,yDom⟩
  have zd : P≤dual (effDom F) (conj F) K a y := by
    change P≤a*‖Y‖^2+inner ℝ K Y-conj F y
    linarith only [lsc]
  have zd' : dual (effDom F) (conj F) K a y≤P :=
    (physical_dual_sup hg hb f K).1 (mem_range_self y)
  have e := le_antisymm zd' zd
  exact ⟨Y,φ,hφ,hY,(contact_iff_dual hg hb f K Y).mpr ⟨y,rfl,e⟩,y,rfl,e⟩

/-- Genuine optimizing at the unchanged pure mark and preservation of the
actual canonical Hilbert–Schmidt distance, at this fixed u. -/
theorem r102_original_mark_removal_preserves_radius
    {Γ β R : ℝ} (hg : 0≤Γ) (hb : 0<β) (K D : Kern) {G V : ℕ→Kern}
    (hG : Tendsto G atTop (𝓝 0))
    (hOpt : ∀ j,V j∈optimizerSet β (physicalF Γ β) (K+G j))
    (close : ∀ᶠ j in atTop,dist (V j) D≤R) :
    ∃ Y∈optimizerSet β (physicalF Γ β) K,dist Y D≤R := by
  obtain ⟨Y,φ,hφ,hY,y,_⟩ := r102_original_remove_generic_mark_fixed hg hb K hG hOpt
  refine ⟨Y,y,le_of_tendsto (hY.dist tendsto_const_nhds) ?_⟩
  exact hφ.tendsto_atTop.eventually close

/-- Literal printed bound (239–241) at the genuine optimizing center
after fixed-u removal. The optimizer is not replaced by the nearby
canonical center in the upper bound. -/
theorem r102_original_printed_probe_sandwich {Γ β u w : ℝ}
    (hg : 0≤Γ) (hb : 0<β) {D Y : Kern}
    (d : D∈optimizerSet β (physicalF Γ β) 0)
    (y : Y∈optimizerSet β (physicalF Γ β) (u • probeMark hb w)) :
    let Δ := envelope β (physicalF Γ β) (u • probeMark hb w)-envelope β (physicalF Γ β) 0
    u*oscProbe β D w≤Δ ∧ Δ≤u*oscProbe β Y w := by
  have f := physicalF_exact hg hb
  constructor
  · have x := contact_compare hg hb f (D:=D) d (u • probeMark hb w)
    rw [zero_sub,inner_neg_right,real_inner_smul_right,probe_pair hb] at x
    linarith only [x]
  · have x := contact_compare hg hb f (D:=Y) y 0
    rw [sub_zero,real_inner_smul_right,probe_pair hb] at x
    exact x

/-- Exact source input, supplied by the original generic-positive
selection argument. No origin derivative or canonical phase uniqueness
is built into it. The optimizer is at each exact fixed marked original
pressure; weakening to a canonical one-site trial would not suffice. -/
def R102OriginalPrintedGenericProbeInput (Γ : ℝ) {β : ℝ} (hb : 0<β) (D : Kern) : Prop :=
  ∀ w>0, ∀ e>0, ∃ r>0, ∀ u∈Ioo (0:ℝ) r,
    ∃ (G : ℕ→Kern) (V : ℕ→Kern), Tendsto G atTop (𝓝 0) ∧
      (∀ j,V j∈optimizerSet β (physicalF Γ β) (u • probeMark hb w+G j)) ∧
      ∀ᶠ j in atTop,dist (V j) D≤e

/-- Ch6 (233–243): fixed ordinary β and positive oscillator, original
n→∞ at each generic mark, removal of other marks at the SAME u,
and only afterward choice of small positive u. This closes just the
original finite-volume right secant, under the printed selection input. -/
theorem r102_original_printed_right_secant {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {D : Kern} (d : D∈optimizerSet β (physicalF Γ β) 0)
    (sel : R102OriginalPrintedGenericProbeInput Γ hb D) :
    SecantUpper Γ hb D := by
  intro w hw ε he
  let F := physicalF Γ β
  let J := probeMark hb w
  have f := physicalF_exact hg hb
  obtain ⟨r,hr,s⟩ := sel w hw (ε/2) (by positivity)
  let u := r/2
  have hu : 0<u := by unfold u; positivity
  have hu' : u<r := by unfold u; linarith
  obtain ⟨G,V,hG,hV,hR⟩ := s u ⟨hu,hu'⟩
  obtain ⟨Y,y,distY⟩ := r102_original_mark_removal_preserves_radius hg hb (u • J) D hG hV hR
  have upper := (r102_original_printed_probe_sandwich hg hb d y).2
  have eY : oscProbe β Y w≤oscProbe β D w+ε/2 := by
    have zz := (le_abs_self _).trans ((probe_change hb Y D w).trans distY)
    linarith only [zz]
  have eY' : oscProbe β Y w<oscProbe β D w+ε := by linarith only [eY,he]
  have s' : envelope β F (u • J)-envelope β F 0<u*(oscProbe β D w+ε) :=
    upper.trans_lt (mul_lt_mul_of_pos_left eY' hu)
  have orig := (marked_pressure_limit hg hb f (u • J)).sub
    (marked_pressure_limit hg hb f 0)
  exact ⟨u,hu,(orig.eventually (gt_mem_nhds s')).mono (fun _ v=>v.le)⟩


end SK
end
end


@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}
variable {x y : ReplicaTape} {q : ℝ}

variable {U V : Finset ℕ} {c d : ℝ}

variable {W : CovPanel m → ℝ} {μ : Measure (History n)} [IsProbabilityMeasure μ]
variable {ν : Measure (History 1)} [IsProbabilityMeasure ν] {ε t : ℝ}


variable {K : Kern}
/-- Exponential nonstatic control at this one fixed marked Hamiltonian.
The intensity is held fixed through every tolerance. -/
def RayPhysicalStatic (Γ β : ℝ) (K : Kern) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, ∀ g : Sample n,
    let ν := tiltedPathLaw Γ β K g
    (ν.prod ν).real (nonstaticEvent β ε n) ≤ Real.exp (-(a*n))

theorem marked17_transfer (hg : 0 ≤ Γ) (hb : 0 < β)
    {r a : ℝ} (ha : 5*r ≤ a) (hd : 3*r ≤ β^2/4*ε^2) 
    {g : Sample n} (l : Real.exp (-(n*r)) ≤ bathRatio Γ β K D g)
    (s : let ν := tiltedPathLaw Γ β K g
         (ν.prod ν).real (nonstaticEvent β ε n) ≤ Real.exp (-(a*n)))
    {μ : Measure (History n)} [IsProbabilityMeasure μ] {b : ℝ} (v : b ≤ n*r)
    (h : Costs μ (correctedLaw Γ β (shiftedMark (β^2/4) K D) g) b) :
    Suppressed β ε r D μ := by
  have := tilted_prob hg hb K g
  have m := cost_chain h (bath_cost hg hb g l)
  constructor
  · refine (h _ (far_bath_meas β ε D n)).trans
      ((mul_le_mul_of_nonneg_left (bath_diag hg hb g l ε) (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)]
  refine (cost_prod m _).trans ((mul_le_mul_of_nonneg_left s (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [
    mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg n)]

theorem marked17_bath (hg : 0 ≤ Γ) (hb : 0 < β) (S : RayPhysicalStatic Γ β K)
    (d : D ∈ optimizerSet β (physicalF Γ β) K) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ BathConclusion Γ β ε r K D := by
  obtain ⟨a,p,j⟩ := S ε he
  let r := min (a/5) (β^2/4*ε^2/3)
  have u : 0 < r := by unfold r;positivity
  have h : 5*r ≤ a := by linarith [show r ≤ a/5 from min_le_left ..]
  have v : 3*r ≤ β^2/4*ε^2 := by linarith [show r ≤ β^2/4*ε^2/3 from min_le_right ..]
  refine ⟨r,u,?_⟩
  obtain ⟨c,i,b⟩ := bath_exception hg hb d u
  refine ⟨c,i,?_⟩
  have w := (tendsto_natCast_atTop_atTop.atTop_mul_const u).eventually
    (eventually_ge_atTop (4*cavityCost β))
  filter_upwards [eventually_gt_atTop 0,b,j,w] with n hn z t y
  refine ⟨z,fun g l => ?_⟩
  have e : g ∉ energyOut n := fun q => l (Or.inr q)
  have m : touchLoss Γ β K D g < r := lt_of_not_ge (fun q => l (Or.inl q))
  have q : Real.exp (-(n*r)) ≤ bathRatio Γ β K D g := by
    rw [ratio_exp hg hb K D hn,Real.exp_le_exp]
    exact neg_le_neg (mul_le_mul_of_nonneg_left m.le (Nat.cast_nonneg _))
  let X := shiftedMark (β^2/4) K D
  have o := corrected_prob hg hb X g
  have o' := cavity_prob hg hb X g
  have r0 : 0 ≤ (n:ℝ)*r := by positivity
  have base : Costs (correctedLaw Γ β X g) (correctedLaw Γ β X g) 0 :=
    fun A _ => by simp
  refine ⟨marked17_transfer hg hb h v q (t g) r0 base,
    marked17_transfer hg hb h v q (t g) (by linarith : 2*cavityCost β ≤ n*r)
      (cavity_cost hg hb X e),fun V M B => ?_⟩
  have o'' := reweight_prob (cavityBath Γ β X g) (V:=V) ⟨M,_,B⟩
  exact marked17_transfer hg hb h v q (t g) (by linarith : 2*(n*r/4)+2*cavityCost β ≤ n*r)
    (perturbed_cost hg hb X e M B)

theorem marked17_diagonal (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2) (S : RayPhysicalStatic Γ β K)
    (d : D ∈ optimizerSet β (physicalF Γ β) K) (j : ℕ) {δ : ℝ} (p : 0 < δ) :
    let X := shiftedMark (β^2/4) K D
      ∀ᶠ n in atTop, ∀ a : ℕ → ℝ, (∀ k, a k ∈ Set.Icc (1:ℝ) 2) →
        (∫ z, diagBill Γ β γ X a D j z ∂combinedLaw n) < δ := by
  let ε := δ/2/((j:ℝ)+1)
  have he : 0 < ε := by unfold ε;positivity
  have t : (j:ℝ)*ε < δ := by
    have w : ((j:ℝ)+1)*ε = δ/2 := mul_div_cancel₀ _ (by positivity)
    nlinarith
  intro X
  obtain ⟨r,b,c,u,v⟩ := marked17_bath hg hb S d he
  have f := (((volume_exp_zero b 2).add (((volume_exp_zero u 1).add
    (volume_exp_zero one_pos 4)).mul_const 2)).const_add ((j:ℝ)*ε))
  simp only [mul_one,one_mul,add_zero,zero_mul] at f
  filter_upwards [eventually_gt_atTop 0,v,small_powers h b,f.eventually (gt_mem_nhds t)]
    with n hn q w l a ha
  let S := badBath Γ β r K D n ×ˢ (Set.univ : Set (PowerDraw n)) ∪
    (Set.univ : Set (Sample n)) ×ˢ badPowers n
  have m : (combinedLaw n).real S ≤ Real.exp (-(n*c)) + 4*Real.exp (-(n:ℝ)) := by
    refine (measureReal_union_le _ _).trans ?_
    rw [combinedLaw,measureReal_prod_prod,measureReal_prod_prod,probReal_univ,probReal_univ,one_mul,mul_one]
    exact add_le_add q.1 (power_rate hn)
  refine (mean_exception (S:=S) (diag_bill_int hg hb hn ha γ X D j)
    (show 0 ≤ (j:ℝ)*ε + Real.exp (-(n*r))*2 by positivity) (C:=2) ?_ ?_).trans_lt ?_
  · filter_upwards [live_ae hg hb hn γ ha X] with z i
    have := i.1
    exact diag_bill_cap ..
  · intro z g
    have i : z.1 ∉ badBath Γ β r K D n := fun x => g (Or.inl ⟨x,trivial⟩)
    have o : z.2 ∉ badPowers n := fun x => g (Or.inr ⟨trivial,x⟩)
    have := cavity_prob hg hb X z.1
    have : IsProbabilityMeasure (livePaths Γ β γ X a z) := reweight_prob _ (draw_tame hn β γ ha o)
    exact diag_outside hb he ((q.2 z.1 i).2.2 _ (common_meas β γ a z.2)
      (fun p => (uniform_cost hn o β γ a ha p).2.trans (w _ o))) j
  · linarith


theorem marked17_array (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ ∈ Ioo (1/4:ℝ) (1/2))
    (S : RayPhysicalStatic Γ β K) (d : D ∈ optimizerSet β (physicalF Γ β) K) :
    ∃ N v ρ, SelectedArray Γ β γ (shiftedMark (β^2/4) K D) N v ρ := by
  let X := shiftedMark (β^2/4) K D
  obtain ⟨N,u,s⟩ := selected_scores hg hb h X
  have b : assSequence Γ β γ X N u := s
  have g : matchedIdentities Γ β γ X N u := by
    refine ⟨b,?_⟩
    intro k δ p
    have t := marked17_diagonal hg hb h.2 S d (k+1) (show 0 < δ/4 by positivity)
    filter_upwards [b.1.eventually t,(b.2.2 k).eventually (gt_mem_nhds (half_pos p))]
      with i l z m e T w c
    obtain ⟨hn,ha,_⟩ := b.2.1 i
    exact (gg_estimate hg hb hn ha γ X D k e ⟨w,1,c⟩ c).trans_lt
      ((add_lt_add z (mul_lt_mul_of_pos_left (l (u i) ha) (by norm_num : (0:ℝ)<2))).trans_eq (by ring))
  obtain ⟨_,_,_,r⟩ := array_extract hg hb g
  exact ⟨_,_,_,r⟩

theorem marked17_rare_test (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (S : RayPhysicalStatic Γ β K) (d : D ∈ optimizerSet β (physicalF Γ β) K) (e : 0 < ε)
    {F : ReplicaPanel m → ℝ} (c : Continuous F) {C : ℝ} (k : 0 ≤ C) (l : ∀ x, |F x| ≤ C) :
    let X := shiftedMark (β^2/4) K D
    ∃ r b : ℝ, 0 < r ∧ 0 < b ∧ ∀ᶠ n in atTop, ∀ a : ℕ → ℝ, (∀ j, a j ∈ Set.Icc (1:ℝ) 2) →
      (∀ p : Fin m → History n, goodFrame hb D ε p → F (overlapPanel β p) ≤ 0) →
      replicaAvg β Γ γ X n a F ≤
        m^2*Real.exp (-(n*r))*C + (Real.exp (-(n*b))+4*Real.exp (-(n:ℝ)))*C := by
  intro X
  obtain ⟨r,u,b,y,g⟩ := marked17_bath hg hb S d e
  refine ⟨r,b,u,y,?_⟩
  filter_upwards [eventually_gt_atTop 0,small_powers h u,g] with n hn v j a ha t
  let T := fun p : Fin m → History n => F (overlapPanel β p)
  have z : Tame T := pair_tame (r:=overlapPanel β) (compact_tame c) (overlap_panel_meas β m n)
  let S := badBath Γ β r K D n ×ˢ (Set.univ : Set (PowerDraw n)) ∪
    (Set.univ : Set (Sample n)) ×ˢ badPowers n
  have w : (combinedLaw n).real S ≤ Real.exp (-(n*b)) + 4*Real.exp (-(n:ℝ)) := by
    refine (measureReal_union_le _ _).trans ?_
    rw [combinedLaw,measureReal_prod_prod,measureReal_prod_prod,probReal_univ,probReal_univ,one_mul,mul_one]
    exact add_le_add j.1 (power_rate hn)
  refine (mean_exception (S:=S) (sample_test_int hg hb hn ha γ X z)
    (by positivity : 0 ≤ (m:ℝ)^2*Real.exp (-(n*r))*C) (C:=C) ?_ ?_).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right w k))
  · filter_upwards [live_ae hg hb hn γ ha X] with p q
    have := q.1
    exact (le_abs_self _).trans (abs_prob (fun _ => l _))
  intro p q
  have i : p.1 ∉ badBath Γ β r K D n := fun x => q (Or.inl ⟨x,trivial⟩)
  have o : p.2 ∉ badPowers n := fun x => q (Or.inr ⟨trivial,x⟩)
  have := cavity_prob hg hb X p.1
  have : IsProbabilityMeasure (livePaths Γ β γ X a p) := reweight_prob _ (draw_tame hn β γ ha o)
  obtain ⟨A,r₁,r₂⟩ := good_outside (μ:=livePaths Γ β γ X a p) hb e ((j.2 p.1 i).2.2 _
    (common_meas β γ a p.2) (fun y => (uniform_cost hn o β γ a ha y).2.trans (v _ o))) m
  exact (mean_exception (S:=A) (tame_int z) le_rfl
    (Eventually.of_forall fun _ => (le_abs_self _).trans (l _)) (fun _ b => t _ (r₂ _ b))).trans
    (by rw [zero_add];exact mul_le_mul_of_nonneg_right r₁ k)

theorem marked17_support_realization
    (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (S : RayPhysicalStatic Γ β K) (d : D ∈ optimizerSet β (physicalF Γ β) K)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) K D) N v ρ)
    (hx : x ∈ ρ.toMeasure.support) (m : ℕ) (e : 0 < ε) :
    ∀ᶠ i in atTop, ∃ p : Fin m → History (N i), goodFrame hb D ε p ∧
      dist (overlapPanel β p) (firstPanel m x) < ε := by
  let F := fun u : ReplicaPanel m => max 0 (ε - dist u (firstPanel m x))
  have c : Continuous F := by unfold F;fun_prop
  have l (u) : |F u| ≤ ε := by
    rw [abs_of_nonneg (show 0 ≤ F u from le_max_left ..)]
    exact max_le e.le (sub_le_self _ dist_nonneg)
  let L := ∫ y, F (firstPanel m y) ∂ρ.toMeasure
  have o := c.comp (first_panel_cont m)
  have b : 0 < L := by
    have j (y : ReplicaTape) : 0 ≤ F (firstPanel m y) := le_max_left ..
    refine lt_of_le_of_ne (integral_nonneg j) ?_
    intro z
    have a := (integral_eq_zero_iff_of_nonneg (f:=fun y => F (firstPanel m y))
      j (compact_int _ o)).mp z.symm
    have f : F (firstPanel m x) = 0 :=
      Measure.support_subset_of_isClosed (isClosed_eq o continuous_const) a hx
    simp [F] at f
    exact e.not_ge f
  obtain ⟨r,b',u,p,q⟩ := marked17_rare_test hg hb h S d e c e.le l
  have f := ((volume_exp_zero u ((m:ℝ)^2)).mul_const ε).add
    (((volume_exp_zero p 1).add (volume_exp_zero one_pos 4)).mul_const ε)
  simp only [one_mul,mul_one,zero_mul,add_zero] at f
  have g := s.sample (m:=m) Fin.val Fin.val_injective F c
  filter_upwards [s.matched.1.1.eventually q,
    (f.comp s.matched.1.1).eventually (gt_mem_nhds (half_pos b)),
    g.eventually (lt_mem_nhds (show L/2 < L from half_lt_self b))] with i j a w
  by_contra! y
  refine w.not_ge ((j (v i) (s.matched.1.2.1 i).2.1 ?_).trans a.le)
  intro z h'
  exact max_le le_rfl (sub_nonpos.mpr (y z h'))

theorem marked17_support_lift
    (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (S : RayPhysicalStatic Γ β K) (d : D ∈ optimizerSet β (physicalF Γ β) K)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) K D) N v ρ)
    (hx : x ∈ ρ.toMeasure.support) {F : ReplicaPanel m → ℝ} (u : Continuous F)
    {C b : ℝ} (l : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ p : Fin m → History n,
      goodFrame hb D δ p → F (overlapPanel β p) ≤ b+C*δ) :
    F (firstPanel m x) ≤ b := by
  by_contra! a
  let c := (F (firstPanel m x) - b)/3
  have j : 0 < c := by unfold c;linarith
  obtain ⟨ε,e,y⟩ := Metric.continuousAt_iff.mp (u.continuousAt (x:=firstPanel m x)) c j
  have t : Continuous (fun z : ℝ => C*z) := by fun_prop
  obtain ⟨δ,p,q,r⟩ := (eventually_mem_nhdsWithin.and
    (((gt_mem_nhds e).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))).and
    (t.continuousWithinAt.eventually (gt_mem_nhds (show C*0 < c by simpa using j))))).exists
  obtain ⟨i,⟨z,w,v⟩,f⟩ := ((marked17_support_realization hg hb h S d s hx m p).and
    (s.matched.1.1.eventually (l δ p))).exists
  have g := y (v.trans q)
  rw [Real.dist_eq] at g
  unfold c at *
  linarith [(abs_lt.mp g).1,f z w]

theorem marked17_selected_endpoint
    (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (S : RayPhysicalStatic Γ β K) (d : D ∈ optimizerSet β (physicalF Γ β) K)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) K D) N v ρ)
    (hx : x ∈ ρ.toMeasure.support) :
    positiveClock (D-pairRead x 0 1 • probeMark hb 0) := by
  refine ⟨fun u v => ?_,fun u => ?_⟩
  · rw [inner_sub_right,inner_sub_right,(contact_positive hg hb d).1,real_inner_smul_right,
      real_inner_smul_right,static_projector,static_projector,mul_comm (∫ t, u t ∂clock)]
  rw [inner_sub_right,real_inner_smul_right,sub_nonneg]
  let F := fun p : ReplicaPanel 2 => |(p (0,1)).val| * inner ℝ (clockRank u u) (probeMark hb 0)
  have j : F (firstPanel 2 x) ≤ inner ℝ (clockRank u u) D := by
    refine marked17_support_lift hg hb h S d s hx (F:=F) (by unfold F;fun_prop) (C:=2*‖clockRank u u‖)
      (fun δ e => Eventually.of_forall fun n p g => ?_)
    exact finite_endpoint hb (p 0,p 1) e
      (pow_le_pow_left₀ (norm_nonneg _) (frame_diagonal hb g 0) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (frame_diagonal hb g 1) 2)
      (frame_pair hb g (show (0:Fin 2) ≠ 1 by decide)) u
  change |pairRead x 0 1| * _ ≤ _ at j
  rw [abs_of_nonneg (selected_nonnegative hg hb s hx (show (0:ℕ) ≠ 1 by decide))] at j
  exact j

theorem marked17_hierarchy_endpoint
    (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (S : RayPhysicalStatic Γ β K) (d : D ∈ optimizerSet β (physicalF Γ β) K)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) K D) N v ρ) :
    ∃ q, AdmissibleTop hb D (overlapMarginal ρ) q := by
  have b : (overlapMarginal ρ).support.Nonempty := by
    obtain ⟨x,a⟩ := (show ∀ᵐ x ∂overlapMarginal ρ, x ∈ (overlapMarginal ρ).support
      from Measure.support_mem_ae).exists
    exact ⟨x,a⟩
  obtain ⟨q,l,w⟩ := Measure.isClosed_support.isCompact.exists_isMaxOn b
    (continuous_subtype_val.continuousOn (s:=(overlapMarginal ρ).support))
  obtain ⟨x,j,z⟩ := compact_marginal ρ l
  refine ⟨q,l,fun u t => ⟨?_,w t⟩,?_⟩
  · exact Measure.support_subset_of_isClosed
      (isClosed_le (continuous_const (y:=(0:ℝ))) continuous_subtype_val)
      (marginal_positive hg hb s) t
  rw [← z]
  exact marked17_selected_endpoint hg hb h S d s j

theorem marked17_annealed_gap [NeZero m] (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (S : RayPhysicalStatic Γ β K) (d : D ∈ optimizerSet β (physicalF Γ β) K) (w : WickExtension m W)
    (a : 0 < t) (e : 0 < ε) :
    let X := shiftedMark (β^2/4) K D
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ᶠ n in atTop, ∀ v : ℕ → ℝ, (∀ j, v j ∈ Set.Icc (1:ℝ) 2) →
      |tensorGain n Γ β γ X v - ringFree Γ β X - idealAvg Γ hb γ D X W n v| ≤
        sampleBill β D m n t ε r + Real.exp (-(n*c))*(2*gridBill β D) +
          4*Real.exp (-(n:ℝ))*(2*gridBill β D) := by
  intro X
  obtain ⟨r,b,c,p,u⟩ := marked17_bath hg hb S d e
  refine ⟨r,c,b,p,?_⟩
  filter_upwards [eventually_gt_atTop 0,u,small_powers h b,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1/ε))] with n hn q l y v j
  have f : |1-cavityAmp n^2| ≤ ε := le_of_mul_le_mul_left
    ((cavity_bounds n).2.trans ((div_lt_iff₀ e).mp y).le) (by positivity : (0:ℝ)<n)
  have g : Integrable (idealTest Γ hb γ D X W v) ((disorder n).prod (powerLaw n)) :=
    sample_test_int hg hb hn j γ X (ideal_tame hg hb D X w)
  have v₁ := (tensor_gain_fubini hg hb hn γ j X).1
  let L := fun z : PowerDraw n => fixedGain Γ β X (commonTilt β γ v z) - ringFree Γ β X
  have v₂ : Integrable L (powerLaw n) := v₁.sub (integrable_const _)
  have v₃ : (∫ z, L z ∂powerLaw n) = tensorGain n Γ β γ X v - ringFree Γ β X := by
    unfold L
    rw [integral_sub v₁ (integrable_const _),integral_const,probReal_univ,one_smul];rfl
  have u₁ : 0 ≤ 2*gridBill β D := mul_nonneg (by norm_num) (grid_nonneg ..)
  have u₂ : 0 ≤ sampleBill β D m n t ε r := by
    unfold sampleBill samplingBill frameCost gridBill covBound;positivity
  rw [← v₃,idealAvg,combinedLaw,integral_prod_symm _ g]
  refine ae_cost_outside v₂ g.integral_prod_right (by positivity) u₁ _ (power_rate hn) ?_ ?_
  · filter_upwards [(common_average hn).1] with z t'
    have v' := vary_tame hn β γ j t' 0 (v 0)
    rw [Function.update_eq_self] at v'
    exact fixed_gap_cap hg hb hn D X w v'
  filter_upwards [g.prod_left_ae] with z iz o
  have v' := draw_tame hn β γ j o
  obtain ⟨k,k'⟩ := fixed_condition hg hb hn X v'
  unfold L
  rw [k']
  refine cost_outside k iz u₂ u₁ _ q.1 ?_ ?_
  · filter_upwards with J
    have := marked_bath_prob hg hb X v' J
    have : IsProbabilityMeasure (livePaths Γ β γ X v (J,z)) := marked_bath_prob hg hb X v' J
    exact (abs_sub ..).trans ((add_le_add (bathW_bound hg hb hn X _)
      (ideal_cap hg hb D X w (a:=v) (γ:=γ) (J,z))).trans_eq (by unfold gridBill;ring))
  intro J o'
  have := marked_bath_prob hg hb X v' J
  exact one_bath_sample hg hb hn w X (μ:=markedBath Γ β X (commonTilt β γ v z) J)
    ((q.2 J o').2.2 _ (common_meas β γ v z) (fun x => (uniform_cost hn o β γ v j x).2.trans (l _ o)))
    e f a

theorem marked17_gap_eventually [NeZero m] (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (S : RayPhysicalStatic Γ β K) (d : D ∈ optimizerSet β (physicalF Γ β) K) (w : WickExtension m W)
    (a : 0 < t) {δ : ℝ} (b : 0 < δ) :
    let X := shiftedMark (β^2/4) K D
    ∀ᶠ n in atTop, ∀ v : ℕ → ℝ, (∀ j, v j ∈ Set.Icc (1:ℝ) 2) →
      |tensorGain n Γ β γ X v - ringFree Γ β X - idealAvg Γ hb γ D X W n v| <
        2*samplingBill (β^2) t m + δ := by
  intro X
  obtain ⟨ε,e,y⟩ := frame_tolerance β D b
  obtain ⟨r,c,l,u,g⟩ := marked17_annealed_gap hg hb h S d w a e
  let C := 2*gridBill β D
  have f := ((((volume_exp_zero l ((m:ℝ)^2)).mul_const C).const_add
    (2*samplingBill (β^2) t m + 2*(frameCost β D*ε))).add
    ((volume_exp_zero u 1).mul_const C)).add ((volume_exp_zero one_pos 4).mul_const C)
  simp only [one_mul,mul_one,zero_mul,add_zero] at f
  filter_upwards [g,f.eventually (gt_mem_nhds (add_lt_add_right y
    (2*samplingBill (β^2) t m)))] with n p q v j
  exact (p v j).trans_lt q

theorem marked17_selected_grids (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (S : RayPhysicalStatic Γ β K) (d : D ∈ optimizerSet β (physicalF Γ β) K)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) K D) N v ρ) {δ : ℝ} (b : 0 < δ) :
    let X := shiftedMark (β^2/4) K D
    ∀ᶠ m in atTop, ∀ W : CovPanel m → ℝ, WickExtension m W →
      ∀ ν, Hierarchy (overlapMarginal ρ) m ν →
        ∀ᶠ i in atTop, |modelGain Γ β γ X N v i - scalarGrid Γ hb D X W ν| < δ := by
  intro X
  have := ring_prob hg hb X
  obtain ⟨t,a,u⟩ := sampling_tolerance (show 0 < δ/5 by positivity) (β^2)
  filter_upwards [eventually_gt_atTop 0,u] with m p q W w ν y
  have : NeZero m := ⟨p.ne'⟩
  have f : Tendsto (fun i => idealAvg Γ hb γ D X W (N i) (v i)) atTop
      (𝓝 (∫ z, scalarSample hb D (ringLaw Γ β X) W z ∂ν)) :=
    hierarchy_integral hg hb s y _ (scalar_sample_cont hb D w)
  filter_upwards [s.matched.1.1.eventually (marked17_gap_eventually hg hb h S d w a
    (show 0 < δ/5 by positivity)),(Metric.tendsto_nhds.mp f (δ/5) (by positivity))] with i j r
  have g := j (v i) (s.matched.1.2.1 i).2.1
  rw [Real.dist_eq] at r
  unfold modelGain scalarGrid
  rw [← sub_sub]
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add g r).trans (by linarith))

theorem marked17_actual_increment_limit (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (S : RayPhysicalStatic Γ β K) (d : D ∈ optimizerSet β (physicalF Γ β) K)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) K D) N v ρ) :
    let X := shiftedMark (β^2/4) K D
    ∃ L, Tendsto (modelGain Γ β γ X N v) atTop (𝓝 L) ∧
      ScalarValue Γ hb D X (overlapMarginal ρ) L ∧ L ≤ physicalF Γ β X := by
  intro X
  let g := modelGain Γ β γ X N v
  have c : CauchySeq g := by
    apply Metric.cauchySeq_iff.mpr
    intro ε e
    obtain ⟨m,p,u⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (marked17_selected_grids hg hb h S d s (half_pos e))).exists
    have : NeZero m := ⟨p.ne'⟩
    obtain ⟨W,w⟩ := wick_extension m
    obtain ⟨n,r⟩ := eventually_atTop.1 (u W w _ (selected_hierarchy hg hb s m))
    refine ⟨n,fun i a j b => ?_⟩
    rw [Real.dist_eq]
    have l := r j b
    rw [abs_sub_comm] at l
    exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (r i a) l).trans_le (le_of_eq (add_halves ε)))
  obtain ⟨L,f⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨L,f,⟨joint_identification hg hb s,?_⟩,?_⟩
  · intro δ b
    filter_upwards [marked17_selected_grids hg hb h S d s (half_pos b)] with m u W w ν r
    have j : |L - scalarGrid Γ hb D X W ν| ≤ δ/2 :=
      le_of_tendsto ((f.sub_const _).abs) ((u W w ν r).mono fun i y => y.le)
    exact j.trans_lt (half_lt_self b)
  have y := (tendsto_one_div_add_atTop_nhds_zero_nat).const_add (physicalF Γ β X)
  rw [add_zero] at y
  exact le_of_tendsto_of_tendsto' f y fun i => (s.matched.1.2.1 i).2.2.le

open ScalarCascade

/-- Marked analogue of the price identification. PhysicalStatic is at the
same K for all tolerances. In particular no limit as K goes to zero occurs. -/
theorem marked17_price (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (S : RayPhysicalStatic Γ β K) (d : D ∈ optimizerSet β (physicalF Γ β) K)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) K D) N v ρ) :
    let X := shiftedMark (β^2/4) K D
    continuumPrice Γ β X (overlapMarginal ρ) = physicalF Γ β X := by
  intro X
  obtain ⟨z,p⟩ := marked17_hierarchy_endpoint hg hb h S d s
  obtain ⟨L,_,g,f⟩ := marked17_actual_increment_limit hg hb h S d s
  have r := marginal_positive hg hb s
  have eq := tendsto_nhds_unique (continuum_price hg hb X r) (price_mesh_limit hg hb s p g)
  exact le_antisymm (eq.le.trans f) (continuum_upper hg hb X r)

/-- At a fixed actual mark one and the same array supplies admissibility,
the scalar pressure equality and the intrinsic terminal theory. -/
theorem marked17_contact (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ ∈ Ioo (1/4:ℝ) (1/2))
    (S : RayPhysicalStatic Γ β K) (d : D ∈ optimizerSet β (physicalF Γ β) K) :
    let X := shiftedMark (β^2/4) K D
    ∃ N v ρ z, SelectedArray Γ β γ X N v ρ ∧
      AdmissibleTop hb D (overlapMarginal ρ) z ∧
      continuumPrice Γ β X (overlapMarginal ρ) = physicalF Γ β X := by
  intro X
  obtain ⟨N,v,ρ,s⟩ := marked17_array hg hb h S d
  obtain ⟨z,p⟩ := marked17_hierarchy_endpoint hg hb h.2 S d s
  exact ⟨N,v,ρ,z,s,p,marked17_price hg hb h.2 S d s⟩

/-- The needed marked midpoint is for the actual selected law, after the
scalar contact. This adapter accepts the cap uniformly for the selected arrays at this optimizer. -/
def RaySampledFloor (Γ : ℝ) (hb : 0 < β) (K Y : Kern) (γ : ℝ) (H : ℝ → ℝ) : Prop :=
  let X := shiftedMark (β^2/4) K Y
  ∀ N v ρ z, SelectedArray Γ β γ X N v ρ →
    AdmissibleTop hb Y (overlapMarginal ρ) z →
    continuumPrice Γ β X (overlapMarginal ρ) = physicalF Γ β X →
    ∀ t, z.val ≤ H t

theorem marked17_attached (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ ∈ Ioo (1/4:ℝ) (1/2))
    (S : RayPhysicalStatic Γ β K) (d : D ∈ optimizerSet β (physicalF Γ β) K)
    {H : ℝ → ℝ} (q : RayClock β H D 1) (cap : RaySampledFloor Γ hb K D γ H) :
    RayMarkedCenter Γ hb K D := by
  obtain ⟨N,v,ρ,z,s,p,e⟩ := marked17_contact hg hb h S d
  exact ⟨H,⟨overlapMarginal ρ,inferInstance⟩,z,q,p.1,p.2.1,e,cap N v ρ z s p e⟩

/-- Shape of the remaining original physical joins, restricted to the
positive oscillator family. No input here prescribes any scalar price,
trial optimizer, direction of selection, top vanishing or small-u limit. -/
def RayPhysicalJoin (Γ : ℝ) (hb : 0 < β) : Prop :=
  ∀ w : ℝ, 0 < w → ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ ε : ℝ, 0 < ε →
    ∃ L, PositiveHarmonics hb ε L ∧
    let J := u • probeMark hb w + L
    RayPhysicalStatic Γ β J ∧ ∃ Y ∈ optimizerSet β (physicalF Γ β) J,
      ∃ H, RayClock β H Y 1 ∧ ∃ γ ∈ Ioo (1/4:ℝ) (1/2), RaySampledFloor Γ hb J Y γ H

theorem marked17_to_attachment (hg : 0 ≤ Γ) (hb : 0 < β)
    (p : RayPhysicalJoin Γ hb) : RayAttachment Γ hb := by
  intro w hw
  filter_upwards [p w hw] with u f ε e
  obtain ⟨L,l,S,Y,d,H,q,γ,h,c⟩ := f ε e
  exact ⟨L,l,Y,d,marked17_attached hg hb h S d q c⟩

variable {C : ℝ → ℝ}

/-- Supply the native printed removal receiver with the genuine perturbed
optimizers themselves. The strength of the base oscillator is never zero. -/
theorem marked17_generic_input (hg : 0 < Γ) (hb : 0 < β)
    (ref : RayClock β C D 1)
    (base : r102RingCov Γ β (r102OrdinaryMark β D) =ᵐ[clock2] r102CircleDyad β C)
    (χ1 : (∫ t in 0..β,C t) < 1)
    (att : RayAttachment Γ hb) :
    R102OriginalPrintedGenericProbeInput Γ hb D := by
  intro w hw e he
  let χ := ∫ t in 0..β,C t
  let A := fun x : ℝ => χ*(β*(2/β^2*x))
  have nonneg : 0 ≤ χ := intervalIntegral.integral_nonneg hb.le (fun t _ => (ref.bound t).1)
  have t : Tendsto A (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (((show Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul
        (2/β^2)).const_mul β).const_mul χ
  have small : ∀ᶠ u : ℝ in 𝓝[>] 0, A u < (1-χ)^2 ∧ A u < β*e^2*(1-χ) :=
    (t.eventually (gt_mem_nhds (pow_pos (sub_pos.mpr χ1) 2))).and
      (t.eventually (gt_mem_nhds (mul_pos (mul_pos hb (pow_pos he 2)) (sub_pos.mpr χ1))))
  obtain ⟨r,p,k⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((att w hw).and small)
  refine ⟨r,p,?_⟩
  intro u hu
  obtain ⟨a,x,y⟩ := k hu
  let ε := fun j : ℕ => 1/((j:ℝ)+1)
  have l : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose G g V v h using fun j => a (ε j) (by unfold ε; positivity)
  have z : Tendsto G atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds l (fun _ => norm_nonneg _) (fun j => (g j).1.le))
  refine ⟨G,V,z,v,?_⟩
  have f : Tendsto (fun j => A (u+ε j)) atTop (𝓝 (A u)) := by
    simpa only [add_zero] using (((l.const_add u).const_mul (2/β^2)).const_mul β).const_mul χ
  filter_upwards [f.eventually (gt_mem_nhds x),f.eventually (gt_mem_nhds y)] with j jx jy
  obtain ⟨B,b⟩ := ray_total_clock hb w hu.1.le (g j)
  have u₁ := mul_le_mul_of_nonneg_left (ray_mass_cap hb b) nonneg
  have u₂ := ray_total_mark_bound hg hb ref base χ1 (v j) (h j) b (u₁.trans_lt jx)
  have u₃ := u₂.trans_lt ((div_lt_iff₀ (sub_pos.mpr χ1)).mpr (u₁.trans_lt jy))
  rw [dist_eq_norm]
  exact (lt_of_pow_lt_pow_left₀ 2 he.le (lt_of_mul_lt_mul_left u₃ hb.le)).le

theorem marked17_printed_secant (hg : 0 < Γ) (hb : 0 < β)
    (ref : RayClock β C D 1)
    (base : r102RingCov Γ β (r102OrdinaryMark β D) =ᵐ[clock2] r102CircleDyad β C)
    (χ1 : (∫ t in 0..β,C t) < 1)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0) (p : RayPhysicalJoin Γ hb) :
    SecantUpper Γ hb D :=
  r102_original_printed_right_secant hg.le hb d
    (marked17_generic_input hg hb ref base χ1 (marked17_to_attachment hg.le hb p))

-- REPORTS
end SK
end
end

#check SK.r102_exact_free_arc
#print axioms SK.r102_exact_free_arc
#check SK.r102_exact_site_arc
#print axioms SK.r102_exact_site_arc
#check SK.r102_ord_pin_chain_mul
#print axioms SK.r102_ord_pin_chain_mul
#check SK.r102_ord_pins_cycle
#print axioms SK.r102_ord_pins_cycle
#check SK.r102_exact_pin_event_cycle
#print axioms SK.r102_exact_pin_event_cycle
#check SK.r102_pair_off_pos
#print axioms SK.r102_pair_off_pos
#check SK.r102_pair_off_lt_diag
#print axioms SK.r102_pair_off_lt_diag
#check SK.r102_pin_J_pos
#print axioms SK.r102_pin_J_pos
#check SK.r102_pin_pref_pos
#print axioms SK.r102_pin_pref_pos
#check SK.r102_free_Ising_bond
#print axioms SK.r102_free_Ising_bond
#check SK.r102_grid_sample_meas
#print axioms SK.r102_grid_sample_meas
#check SK.r102_grid_rail_pin
#print axioms SK.r102_grid_rail_pin
#check SK.r102_grid_sample_atom
#print axioms SK.r102_grid_sample_atom
#check SK.r102_grid_law_prob
#print axioms SK.r102_grid_law_prob
#check SK.r102_grid_atom_mass
#print axioms SK.r102_grid_atom_mass
#check SK.r102_grid_atom_cycle
#print axioms SK.r102_grid_atom_cycle
#check SK.r102_grid_integral_sum
#print axioms SK.r102_grid_integral_sum
#check SK.r102_grid_action_sample
#print axioms SK.r102_grid_action_sample
#check SK.r102_grid_normalized_projection
#print axioms SK.r102_grid_normalized_projection
#check SK.r102_grid_remove_common_pref
#print axioms SK.r102_grid_remove_common_pref
#check SK.r102_grid_index_eq
#print axioms SK.r102_grid_index_eq
#check SK.r102_grid_rail_index
#print axioms SK.r102_grid_rail_index
#check SK.r102_grid_pin_Ioc
#print axioms SK.r102_grid_pin_Ioc
#check SK.r102_grid_time_eq
#print axioms SK.r102_grid_time_eq
#check SK.r102_backbone_duration_pos
#print axioms SK.r102_backbone_duration_pos
#check SK.r102_backbone_pref_pos
#print axioms SK.r102_backbone_pref_pos
#check SK.r102_backbone_chain_Ising
#print axioms SK.r102_backbone_chain_Ising
#check SK.r102_sort_grid_mem
#print axioms SK.r102_sort_grid_mem
#check SK.r102_sorted_grid_strict
#print axioms SK.r102_sorted_grid_strict
#check SK.r102_sorted_grid_nonempty
#print axioms SK.r102_sorted_grid_nonempty
#check SK.r102_grid_base_Ising
#print axioms SK.r102_grid_base_Ising
#check SK.RandomCurrent.modtwo_cancel
#print axioms SK.RandomCurrent.modtwo_cancel
#check SK.RandomCurrent.pair_swap
#print axioms SK.RandomCurrent.pair_swap
#check SK.RandomCurrent.pair_same
#print axioms SK.RandomCurrent.pair_same
#check SK.RandomCurrent.pair_concat
#print axioms SK.RandomCurrent.pair_concat
#check SK.RandomCurrent.sources_add
#print axioms SK.RandomCurrent.sources_add
#check SK.RandomCurrent.sources_zero
#print axioms SK.RandomCurrent.sources_zero
#check SK.RandomCurrent.source_one_copy
#print axioms SK.RandomCurrent.source_one_copy
#check SK.RandomCurrent.path_sources
#print axioms SK.RandomCurrent.path_sources
#check SK.RandomCurrent.toggle_twice
#print axioms SK.RandomCurrent.toggle_twice
#check SK.RandomCurrent.switch_count
#print axioms SK.RandomCurrent.switch_count
#check SK.RandomCurrent.switch_weighted_sum
#print axioms SK.RandomCurrent.switch_weighted_sum
#check SK.RandomCurrent.first_excess_sources
#print axioms SK.RandomCurrent.first_excess_sources
#check SK.RandomCurrent.sign_square
#print axioms SK.RandomCurrent.sign_square
#check SK.RandomCurrent.sign_flip
#print axioms SK.RandomCurrent.sign_flip
#check SK.RandomCurrent.char_mul
#print axioms SK.RandomCurrent.char_mul
#check SK.RandomCurrent.character_add
#print axioms SK.RandomCurrent.character_add
#check SK.RandomCurrent.character_zero
#print axioms SK.RandomCurrent.character_zero
#check SK.RandomCurrent.character_pair
#print axioms SK.RandomCurrent.character_pair
#check SK.RandomCurrent.flipSite_involutive
#print axioms SK.RandomCurrent.flipSite_involutive
#check SK.RandomCurrent.character_flip
#print axioms SK.RandomCurrent.character_flip
#check SK.RandomCurrent.spin_orthogonality
#print axioms SK.RandomCurrent.spin_orthogonality
#check SK.RandomCurrent.edgeWeight_nonneg
#print axioms SK.RandomCurrent.edgeWeight_nonneg
#check SK.RandomCurrent.peel_weight
#print axioms SK.RandomCurrent.peel_weight
#check SK.RandomCurrent.peel_bound
#print axioms SK.RandomCurrent.peel_bound
#check SK.RandomCurrent.split_weight
#print axioms SK.RandomCurrent.split_weight
#check SK.RandomCurrent.one_bond_exp
#print axioms SK.RandomCurrent.one_bond_exp
#check SK.RandomCurrent.subset_character
#print axioms SK.RandomCurrent.subset_character
#check SK.RandomCurrent.ising_expansion
#print axioms SK.RandomCurrent.ising_expansion
#check SK.RandomCurrent.source_add_zero_iff
#print axioms SK.RandomCurrent.source_add_zero_iff
#check SK.RandomCurrent.ising_source_expansion
#print axioms SK.RandomCurrent.ising_source_expansion
#check SK.RandomCurrent.parity_even_series
#print axioms SK.RandomCurrent.parity_even_series
#check SK.RandomCurrent.parity_odd_series
#print axioms SK.RandomCurrent.parity_odd_series
#check SK.RandomCurrent.edge_product_tsum
#print axioms SK.RandomCurrent.edge_product_tsum
#check SK.RandomCurrent.parity_source_exact
#print axioms SK.RandomCurrent.parity_source_exact
#check SK.RandomCurrent.factorial_parity_mass
#print axioms SK.RandomCurrent.factorial_parity_mass
#check SK.RandomCurrent.parityWeight_nonneg
#print axioms SK.RandomCurrent.parityWeight_nonneg
#check SK.RandomCurrent.parity_sector_tsum
#print axioms SK.RandomCurrent.parity_sector_tsum
#check SK.RandomCurrent.factorial_current_partition
#print axioms SK.RandomCurrent.factorial_current_partition
#check SK.RandomCurrent.sign_xor
#print axioms SK.RandomCurrent.sign_xor
#check SK.RandomCurrent.ghost_bond
#print axioms SK.RandomCurrent.ghost_bond
#check SK.RandomCurrent.ghost_magnetization
#print axioms SK.RandomCurrent.ghost_magnetization
#check SK.RandomCurrent.ghost_action_exact
#print axioms SK.RandomCurrent.ghost_action_exact
#check SK.RandomCurrent.ghost_sum_exact
#print axioms SK.RandomCurrent.ghost_sum_exact
#check SK.RandomCurrent.isingSpinSum_eq_current
#print axioms SK.RandomCurrent.isingSpinSum_eq_current
#check SK.RandomCurrent.normalized_spin_eq_current
#print axioms SK.RandomCurrent.normalized_spin_eq_current
#check SK.RandomCurrent.ghostAction_sum_is_edges
#print axioms SK.RandomCurrent.ghostAction_sum_is_edges
#check SK.RandomCurrent.ghost_weighted_avg
#print axioms SK.RandomCurrent.ghost_weighted_avg
#check SK.RandomCurrent.biased_bond_eq_ghost_current
#print axioms SK.RandomCurrent.biased_bond_eq_ghost_current
#check SK.RandomCurrent.biased_one_eq_ghost_current
#print axioms SK.RandomCurrent.biased_one_eq_ghost_current
#check SK.RandomCurrent.biased_connected_ghost_current
#print axioms SK.RandomCurrent.biased_connected_ghost_current
#check SK.r102_grid_list_sum
#print axioms SK.r102_grid_list_sum
#check SK.r102_actual_ising_action
#print axioms SK.r102_actual_ising_action
#check SK.r102_actual_ising_coupling_nonneg
#print axioms SK.r102_actual_ising_coupling_nonneg
#check SK.r102_actual_ising_bias_nonneg
#print axioms SK.r102_actual_ising_bias_nonneg
#check SK.r102_actual_ising_normalized
#print axioms SK.r102_actual_ising_normalized
#check SK.r102_mesh_spin_on_cell
#print axioms SK.r102_mesh_spin_on_cell
#check SK.r102_mesh_dyad_on_cell
#print axioms SK.r102_mesh_dyad_on_cell
#check SK.r102_actual_ising_connected
#print axioms SK.r102_actual_ising_connected
#check SK.r102_actual_ising_zero_bias
#print axioms SK.r102_actual_ising_zero_bias
#check SK.r102_mesh_tilt_tame
#print axioms SK.r102_mesh_tilt_tame
#check SK.r102_mesh_connected_joint
#print axioms SK.r102_mesh_connected_joint
#check SK.r102_mesh_connected_cap
#print axioms SK.r102_mesh_connected_cap
#check SK.r102_mixed_current_passage
#print axioms SK.r102_mixed_current_passage
#check SK.r102_pos_mark_integrable
#print axioms SK.r102_pos_mark_integrable
#check SK.r102_current_sum_le_both_orientations
#print axioms SK.r102_current_sum_le_both_orientations
#check SK.r102_current_sum_le_twice_single
#print axioms SK.r102_current_sum_le_twice_single
#check SK.RandomCurrent.red_color_count
#print axioms SK.RandomCurrent.red_color_count
#check SK.RandomCurrent.labeled_copy_weight
#print axioms SK.RandomCurrent.labeled_copy_weight
#check SK.RandomCurrent.reach_edge_same_component
#print axioms SK.RandomCurrent.reach_edge_same_component
#check SK.RandomCurrent.first_edge_exit
#print axioms SK.RandomCurrent.first_edge_exit
#check SK.RandomCurrent.first_excess_edge
#print axioms SK.RandomCurrent.first_excess_edge
#check SK.RandomCurrent.component_source_zero
#print axioms SK.RandomCurrent.component_source_zero
#check SK.RandomCurrent.source_pair_connected
#print axioms SK.RandomCurrent.source_pair_connected
#check SK.RandomCurrent.both_sources_switch
#print axioms SK.RandomCurrent.both_sources_switch
#check SK.RandomCurrent.fixed_mixed_color_cancellation
#print axioms SK.RandomCurrent.fixed_mixed_color_cancellation
#check SK.RandomCurrent.fixed_color_count
#print axioms SK.RandomCurrent.fixed_color_count
#check SK.RandomCurrent.fixed_color_weight
#print axioms SK.RandomCurrent.fixed_color_weight
#check SK.RandomCurrent.blue_red_counts
#print axioms SK.RandomCurrent.blue_red_counts
#check SK.RandomCurrent.copy_count_sources
#print axioms SK.RandomCurrent.copy_count_sources
#check SK.RandomCurrent.countSource_add
#print axioms SK.RandomCurrent.countSource_add
#check SK.RandomCurrent.edgeWeights_nonneg
#print axioms SK.RandomCurrent.edgeWeights_nonneg
#check SK.RandomCurrent.countWeight_eq_real
#print axioms SK.RandomCurrent.countWeight_eq_real
#check SK.RandomCurrent.countWeight_split
#print axioms SK.RandomCurrent.countWeight_split
#check SK.RandomCurrent.redCount_le
#print axioms SK.RandomCurrent.redCount_le
#check SK.RandomCurrent.fiber_weight_ofReal
#print axioms SK.RandomCurrent.fiber_weight_ofReal
#check SK.RandomCurrent.tsum_const_natCard
#print axioms SK.RandomCurrent.tsum_const_natCard
#check SK.RandomCurrent.copy_sector_iff
#print axioms SK.RandomCurrent.copy_sector_iff
#check SK.RandomCurrent.colorMass_reindexed
#print axioms SK.RandomCurrent.colorMass_reindexed
#check SK.RandomCurrent.sameLaw_source_product
#print axioms SK.RandomCurrent.sameLaw_source_product
#check SK.RandomCurrent.red_source_active
#print axioms SK.RandomCurrent.red_source_active
#check SK.RandomCurrent.red_source_connects
#print axioms SK.RandomCurrent.red_source_connects
#check SK.RandomCurrent.disconnected_negative_empty
#print axioms SK.RandomCurrent.disconnected_negative_empty
#check SK.RandomCurrent.excess_peel_weighted
#print axioms SK.RandomCurrent.excess_peel_weighted
#check SK.RandomCurrent.translate_colors
#print axioms SK.RandomCurrent.translate_colors
#check SK.RandomCurrent.fixed_GKS
#print axioms SK.RandomCurrent.fixed_GKS
#check SK.RandomCurrent.fixed_ghost_switch
#print axioms SK.RandomCurrent.fixed_ghost_switch
#check SK.RandomCurrent.currentPartition_ne_top
#print axioms SK.RandomCurrent.currentPartition_ne_top
#check SK.RandomCurrent.empty_current_toReal_pos
#print axioms SK.RandomCurrent.empty_current_toReal_pos
#check SK.RandomCurrent.actual_current_GKS
#print axioms SK.RandomCurrent.actual_current_GKS
#check SK.RandomCurrent.actual_normalized_GKS
#print axioms SK.RandomCurrent.actual_normalized_GKS
#check SK.RandomCurrent.actual_normalized_monomial_nonneg
#print axioms SK.RandomCurrent.actual_normalized_monomial_nonneg
#check SK.r102_label_excess_eq
#print axioms SK.r102_label_excess_eq
#check SK.r102_mesh_mixed_integrable
#print axioms SK.r102_mesh_mixed_integrable
#check SK.r102_mesh_mixed_bound_from_finite
#print axioms SK.r102_mesh_mixed_bound_from_finite
#check SK.r102_actual_mixed_from_finite
#print axioms SK.r102_actual_mixed_from_finite
#check SK.r102_finite_G_nonnegative
#print axioms SK.r102_finite_G_nonnegative
#check SK.r102_finite_R_nonnegative
#print axioms SK.r102_finite_R_nonnegative
#check SK.r102_comparator_of_graph_bound
#print axioms SK.r102_comparator_of_graph_bound
#check SK.r102_ordinary_positive_part
#print axioms SK.r102_ordinary_positive_part
#check SK.r102_ordinary_mixed_from_finite
#print axioms SK.r102_ordinary_mixed_from_finite
#check SK.r102_two_pin_sort
#print axioms SK.r102_two_pin_sort
#check SK.r102_closed_pin_zero
#print axioms SK.r102_closed_pin_zero
#check SK.r102_free_rail_periodic_ae
#print axioms SK.r102_free_rail_periodic_ae
#check SK.r102_rail_zero
#print axioms SK.r102_rail_zero
#check SK.r102_rail_one
#print axioms SK.r102_rail_one
#check SK.r102_true_spin_periodic_ae
#print axioms SK.r102_true_spin_periodic_ae
#check SK.r102_true_dyad_periodic_left_ae
#print axioms SK.r102_true_dyad_periodic_left_ae
#check SK.r102_true_dyad_periodic_right_ae
#print axioms SK.r102_true_dyad_periodic_right_ae
#check SK.r102_expoE_ae_congr
#print axioms SK.r102_expoE_ae_congr
#check SK.r102_ring_cov_wrap_left
#print axioms SK.r102_ring_cov_wrap_left
#check SK.r102_ring_cov_wrap_right
#print axioms SK.r102_ring_cov_wrap_right
#check SK.r102_ring_conn_wrap_left
#print axioms SK.r102_ring_conn_wrap_left
#check SK.r102_ring_conn_wrap_right
#print axioms SK.r102_ring_conn_wrap_right
#check SK.r102_ordinary_mixed_closed_circle
#print axioms SK.r102_ordinary_mixed_closed_circle
#check SK.r102_ising_sign_flip
#print axioms SK.r102_ising_sign_flip
#check SK.r102_ising_action_flip
#print axioms SK.r102_ising_action_flip
#check SK.r102_ising_magnetization_zero
#print axioms SK.r102_ising_magnetization_zero
#check SK.r102_biased_mesh_spin_E_limit
#print axioms SK.r102_biased_mesh_spin_E_limit
#check SK.r102_mesh_zero_magnetization
#print axioms SK.r102_mesh_zero_magnetization
#check SK.r102_ring_zero_magnetization
#print axioms SK.r102_ring_zero_magnetization
#check SK.r102_ring_zero_bias_connected
#print axioms SK.r102_ring_zero_bias_connected
#check SK.r102_ring_cov_mark_limit
#print axioms SK.r102_ring_cov_mark_limit
#check SK.r102_action_field_reverse
#print axioms SK.r102_action_field_reverse
#check SK.r102_weighted_field_reverse
#print axioms SK.r102_weighted_field_reverse
#check SK.r102_connected_field_reverse
#print axioms SK.r102_connected_field_reverse
#check SK.r102_finite_response_field_reverse
#print axioms SK.r102_finite_response_field_reverse
#check SK.r102_finite_comparator_field_abs
#print axioms SK.r102_finite_comparator_field_abs
#check SK.r102_ring_response_field_reverse
#print axioms SK.r102_ring_response_field_reverse
#check SK.r102_ordinary_mixed_signed_circle
#print axioms SK.r102_ordinary_mixed_signed_circle
#check SK.RandomCurrent.countWeight_split_below
#print axioms SK.RandomCurrent.countWeight_split_below
#check SK.RandomCurrent.upperSource_partition_split
#print axioms SK.RandomCurrent.upperSource_partition_split
#check SK.RandomCurrent.add_charge_iff
#print axioms SK.RandomCurrent.add_charge_iff
#check SK.RandomCurrent.colorMass_residual
#print axioms SK.RandomCurrent.colorMass_residual
#check SK.RandomCurrent.split_upper_residual
#print axioms SK.RandomCurrent.split_upper_residual
#check SK.RandomCurrent.mixed_source_product
#print axioms SK.RandomCurrent.mixed_source_product
#check SK.RandomCurrent.copy_count_all
#print axioms SK.RandomCurrent.copy_count_all
#check SK.RandomCurrent.copy_all_sources
#print axioms SK.RandomCurrent.copy_all_sources
#check SK.RandomCurrent.total_actual_source
#print axioms SK.RandomCurrent.total_actual_source
#check SK.RandomCurrent.actual_first_surplus
#print axioms SK.RandomCurrent.actual_first_surplus
#check SK.RandomCurrent.add_back_peel
#print axioms SK.RandomCurrent.add_back_peel
#check SK.RandomCurrent.source_singleMult
#print axioms SK.RandomCurrent.source_singleMult
#check SK.RandomCurrent.source_afterPeel
#print axioms SK.RandomCurrent.source_afterPeel
#check SK.RandomCurrent.surplus_weight_shift
#print axioms SK.RandomCurrent.surplus_weight_shift
#check SK.RandomCurrent.actual_peel_weight
#print axioms SK.RandomCurrent.actual_peel_weight
#check SK.RandomCurrent.ghost_numerator_split
#print axioms SK.RandomCurrent.ghost_numerator_split
#check SK.RandomCurrent.ghostCutMass_ne_top
#print axioms SK.RandomCurrent.ghostCutMass_ne_top
#check SK.RandomCurrent.ghostCut_normalized
#print axioms SK.RandomCurrent.ghostCut_normalized
#check SK.RandomCurrent.actual_biased_connected_eq_cut
#print axioms SK.RandomCurrent.actual_biased_connected_eq_cut
#check SK.RandomCurrent.actual_biased_connected_nonneg
#print axioms SK.RandomCurrent.actual_biased_connected_nonneg
#check SK.RandomCurrent.mem_currentComponent
#print axioms SK.RandomCurrent.mem_currentComponent
#check SK.RandomCurrent.root_mem_currentComponent
#print axioms SK.RandomCurrent.root_mem_currentComponent
#check SK.RandomCurrent.active_endpoints_same_component
#print axioms SK.RandomCurrent.active_endpoints_same_component
#check SK.RandomCurrent.current_component_boundary_zero
#print axioms SK.RandomCurrent.current_component_boundary_zero
#check SK.RandomCurrent.count_component_decomposition
#print axioms SK.RandomCurrent.count_component_decomposition
#check SK.RandomCurrent.exact_countWeight_partition_on_cut
#print axioms SK.RandomCurrent.exact_countWeight_partition_on_cut
#check SK.RandomCurrent.ghost_component_countWeight_split
#print axioms SK.RandomCurrent.ghost_component_countWeight_split
#check SK.RandomCurrent.actual_pairCountMass_reindexed
#print axioms SK.RandomCurrent.actual_pairCountMass_reindexed
#check SK.RandomCurrent.ghostCut_mass_raw_pair
#print axioms SK.RandomCurrent.ghostCut_mass_raw_pair
#check SK.RandomCurrent.total_empty_mass_raw_pair
#print axioms SK.RandomCurrent.total_empty_mass_raw_pair
#check SK.RandomCurrent.masked_countWeight_eq
#print axioms SK.RandomCurrent.masked_countWeight_eq
#check SK.RandomCurrent.masked_countWeight_zero
#print axioms SK.RandomCurrent.masked_countWeight_zero
#check SK.RandomCurrent.partition_masked
#print axioms SK.RandomCurrent.partition_masked
#check SK.RandomCurrent.countSource_support_inside
#print axioms SK.RandomCurrent.countSource_support_inside
#check SK.RandomCurrent.countSource_support_outside
#print axioms SK.RandomCurrent.countSource_support_outside
#check SK.RandomCurrent.splitCopies_endpoint
#print axioms SK.RandomCurrent.splitCopies_endpoint
#check SK.RandomCurrent.inside_of_copy
#print axioms SK.RandomCurrent.inside_of_copy
#check SK.RandomCurrent.outside_of_copy
#print axioms SK.RandomCurrent.outside_of_copy
#check SK.RandomCurrent.sum_walk_stays_inside
#print axioms SK.RandomCurrent.sum_walk_stays_inside
#check SK.RandomCurrent.cut_walk_inside
#print axioms SK.RandomCurrent.cut_walk_inside
#check SK.RandomCurrent.cut_inside_walk_include
#print axioms SK.RandomCurrent.cut_inside_walk_include
#check SK.RandomCurrent.cut_component_inside_only
#print axioms SK.RandomCurrent.cut_component_inside_only
#check SK.RandomCurrent.masked_source_add_iff
#print axioms SK.RandomCurrent.masked_source_add_iff
#check SK.RandomCurrent.pair_sector_support
#print axioms SK.RandomCurrent.pair_sector_support
#check SK.RandomCurrent.pair_atComponent_supported
#print axioms SK.RandomCurrent.pair_atComponent_supported
#check SK.RandomCurrent.pair_atComponent_factor
#print axioms SK.RandomCurrent.pair_atComponent_factor
#check SK.RandomCurrent.currentPartition_mono_product
#print axioms SK.RandomCurrent.currentPartition_mono_product
#check SK.RandomCurrent.currentMoment_mono_ordered
#print axioms SK.RandomCurrent.currentMoment_mono_ordered
#check SK.RandomCurrent.currentMoment_mono
#print axioms SK.RandomCurrent.currentMoment_mono
#check SK.RandomCurrent.zero_ghost_current_bond
#print axioms SK.RandomCurrent.zero_ghost_current_bond
#check SK.RandomCurrent.component_partition_sum
#print axioms SK.RandomCurrent.component_partition_sum
#check SK.RandomCurrent.atComponent_without_root_zero
#print axioms SK.RandomCurrent.atComponent_without_root_zero
#check SK.RandomCurrent.atComponent_xy_cross_zero
#print axioms SK.RandomCurrent.atComponent_xy_cross_zero
#check SK.RandomCurrent.normalized_partition_eq
#print axioms SK.RandomCurrent.normalized_partition_eq
#check SK.RandomCurrent.atComponent_sector_cov
#print axioms SK.RandomCurrent.atComponent_sector_cov
#check SK.RandomCurrent.atComponent_empty_sum
#print axioms SK.RandomCurrent.atComponent_empty_sum
#check SK.RandomCurrent.atComponent_empty_ne_top
#print axioms SK.RandomCurrent.atComponent_empty_ne_top
#check SK.RandomCurrent.componentProb_sum
#print axioms SK.RandomCurrent.componentProb_sum
#check SK.RandomCurrent.componentProb_ge_zero
#print axioms SK.RandomCurrent.componentProb_ge_zero
#check SK.RandomCurrent.cutCov_ge_zero
#print axioms SK.RandomCurrent.cutCov_ge_zero
#check SK.RandomCurrent.ghost_cut_weighted_sum
#print axioms SK.RandomCurrent.ghost_cut_weighted_sum
#check SK.RandomCurrent.ghost_cut_original_mixture
#print axioms SK.RandomCurrent.ghost_cut_original_mixture
#check SK.RandomCurrent.actual_biased_connected_mixture
#print axioms SK.RandomCurrent.actual_biased_connected_mixture
#check SK.RandomCurrent.actual_biased_cov_dominated
#print axioms SK.RandomCurrent.actual_biased_cov_dominated
#check SK.RandomCurrent.apply_excess_transport
#print axioms SK.RandomCurrent.apply_excess_transport
#check SK.RandomCurrent.actual_sector_first_excess
#print axioms SK.RandomCurrent.actual_sector_first_excess
#check SK.RandomCurrent.actual_transport_tsum
#print axioms SK.RandomCurrent.actual_transport_tsum
#check SK.RandomCurrent.summed_edgeTransportMass
#print axioms SK.RandomCurrent.summed_edgeTransportMass
#check SK.RandomCurrent.ordered_actual_current_bound
#print axioms SK.RandomCurrent.ordered_actual_current_bound
#check SK.RandomCurrent.zeroFieldCov_nonneg
#print axioms SK.RandomCurrent.zeroFieldCov_nonneg
#check SK.RandomCurrent.ordered_original_zerofield_comparison
#print axioms SK.RandomCurrent.ordered_original_zerofield_comparison
#check SK.RandomCurrent.unordered_original_zerofield_comparison
#print axioms SK.RandomCurrent.unordered_original_zerofield_comparison
#check SK.RandomCurrent.zeroFieldCov_ghost_cut_lower
#print axioms SK.RandomCurrent.zeroFieldCov_ghost_cut_lower
#check SK.RandomCurrent.cutCov_mixed_compare
#print axioms SK.RandomCurrent.cutCov_mixed_compare
#check SK.RandomCurrent.actual_mixed_ising_current_comparison
#print axioms SK.RandomCurrent.actual_mixed_ising_current_comparison
#check SK.r102_weighted_zero_eq_current
#print axioms SK.r102_weighted_zero_eq_current
#check SK.r102_actual_mixed_finite
#print axioms SK.r102_actual_mixed_finite
#check SK.r102_ordinary_mark_nonnegative
#print axioms SK.r102_ordinary_mark_nonnegative
#check SK.r102_actual_ordinary_mixed_comparison
#print axioms SK.r102_actual_ordinary_mixed_comparison
#check SK.ActualTerminal.integrate_rowTriple
#print axioms SK.ActualTerminal.integrate_rowTriple
#check SK.ActualTerminal.ordered_positive_row
#print axioms SK.ActualTerminal.ordered_positive_row
#check SK.ActualTerminal.averaged_ordered_rows
#print axioms SK.ActualTerminal.averaged_ordered_rows
#check SK.ActualTerminal.strict_physical_row_from_selected
#print axioms SK.ActualTerminal.strict_physical_row_from_selected
#check SK.ActualTerminal.whole_clock_current_integral
#print axioms SK.ActualTerminal.whole_clock_current_integral
#check SK.ActualTerminal.whole_clock_ordered_positive
#print axioms SK.ActualTerminal.whole_clock_ordered_positive
#check SK.ActualTerminal.integrate_connected_variance
#print axioms SK.ActualTerminal.integrate_connected_variance
#check SK.ActualTerminal.actual_terminal_tilt_eq
#print axioms SK.ActualTerminal.actual_terminal_tilt_eq
#check SK.ActualTerminal.actual_terminal_deriv_connected
#print axioms SK.ActualTerminal.actual_terminal_deriv_connected
#check SK.ActualTerminal.whole_clock_selected_strict
#print axioms SK.ActualTerminal.whole_clock_selected_strict
#check SK.ActualTerminal.actual_terminal_strict_of_whole_clock
#print axioms SK.ActualTerminal.actual_terminal_strict_of_whole_clock
#check SK.r102_circle_dyad_meas
#print axioms SK.r102_circle_dyad_meas
#check SK.r102_circle_row_mass
#print axioms SK.r102_circle_row_mass
#check SK.r102_circle_col_mass
#print axioms SK.r102_circle_col_mass
#check SK.r102_residual_field_corrected_mark
#print axioms SK.r102_residual_field_corrected_mark
#check SK.r102_actual_marked_terminal_exponent_match
#print axioms SK.r102_actual_marked_terminal_exponent_match
#check SK.r102_right_actual_connected_joint
#print axioms SK.r102_right_actual_connected_joint
#check SK.r102_right_actual_connected_bound
#print axioms SK.r102_right_actual_connected_bound
#check SK.r102_actual_marked_contact_static_test
#print axioms SK.r102_actual_marked_contact_static_test
#check SK.r102_actual_marked_static_contact_susceptibility
#print axioms SK.r102_actual_marked_static_contact_susceptibility
#check SK.r102_marked_literal_clock_mass
#print axioms SK.r102_marked_literal_clock_mass
#check SK.r102_actual_marked_literal_residual_mass
#print axioms SK.r102_actual_marked_literal_residual_mass
#check SK.r102_insert_periodic_actual_pair
#print axioms SK.r102_insert_periodic_actual_pair
#check SK.r102_actual_periodic_marked_terminal_word
#print axioms SK.r102_actual_periodic_marked_terminal_word
#check SK.r102_actual_periodic_marked_stationary_mean
#print axioms SK.r102_actual_periodic_marked_stationary_mean
#check SK.r102_actual_marked_contact_diagonal_test
#print axioms SK.r102_actual_marked_contact_diagonal_test
#check SK.r102_actual_marked_contact_uncentered_dyad
#print axioms SK.r102_actual_marked_contact_uncentered_dyad
#check SK.r102_actual_periodic_marked_contact_terminal_AE
#print axioms SK.r102_actual_periodic_marked_contact_terminal_AE
#check SK.dyad_tame
#print axioms SK.dyad_tame
#check SK.right_periodic_mass_prod
#print axioms SK.right_periodic_mass_prod
#check SK.r102_original_AE_right_physical_scalar_step
#print axioms SK.r102_original_AE_right_physical_scalar_step
#check SK.ray_mass_cut
#print axioms SK.ray_mass_cut
#check SK.ray_mass_one
#print axioms SK.ray_mass_one
#check SK.ray_ball_inside
#print axioms SK.ray_ball_inside
#check SK.ray_mass_uniform
#print axioms SK.ray_mass_uniform
#check SK.ray_bad_small
#print axioms SK.ray_bad_small
#check SK.ray_bad_union
#print axioms SK.ray_bad_union
#check SK.ray_suppressed_off
#print axioms SK.ray_suppressed_off
#check SK.ray_suppressed_avoids
#print axioms SK.ray_suppressed_avoids
#check SK.ray_support_exact
#print axioms SK.ray_support_exact
#check SK.ray_extract
#print axioms SK.ray_extract
#check SK.ray_limit_exists
#print axioms SK.ray_limit_exists
#check SK.ray_quenched_cut
#print axioms SK.ray_quenched_cut
#check SK.ray_limit_avoids
#print axioms SK.ray_limit_avoids
#check SK.ray_diagonal_meas
#print axioms SK.ray_diagonal_meas
#check SK.ray_diagonal_event
#print axioms SK.ray_diagonal_event
#check SK.ray_open_escape
#print axioms SK.ray_open_escape
#check SK.ray_support_optimal
#print axioms SK.ray_support_optimal
#check SK.ray_ordered
#print axioms SK.ray_ordered
#check SK.ray_probe_regular
#print axioms SK.ray_probe_regular
#check SK.ray_small_regular
#print axioms SK.ray_small_regular
#check SK.ray_probe_cont
#print axioms SK.ray_probe_cont
#check SK.ray_regular_selection
#print axioms SK.ray_regular_selection
#check SK.ray_moving_open
#print axioms SK.ray_moving_open
#check SK.ray_pair_event
#print axioms SK.ray_pair_event
#check SK.ray_pair_exp
#print axioms SK.ray_pair_exp
#check SK.ray_static_uniform
#print axioms SK.ray_static_uniform
#check SK.ray_support_lift
#print axioms SK.ray_support_lift
#check SK.ray_double_compact
#print axioms SK.ray_double_compact
#check SK.ray_removed_exists
#print axioms SK.ray_removed_exists
#check SK.ray_lift_removed
#print axioms SK.ray_lift_removed
#check SK.ray_removed_static
#print axioms SK.ray_removed_static
#check SK.ray_removed_face
#print axioms SK.ray_removed_face
#check SK.ray_removed_common
#print axioms SK.ray_removed_common
#check SK.ray_removed_has_point
#print axioms SK.ray_removed_has_point
#check SK.ray_removed_slope
#print axioms SK.ray_removed_slope
#check SK.ray_thermodynamic_upper
#print axioms SK.ray_thermodynamic_upper
#check SK.ray_secant_iff
#print axioms SK.ray_secant_iff
#check SK.ray_secant_iff_all
#print axioms SK.ray_secant_iff_all
#check SK.ray_secant_iff_exp
#print axioms SK.ray_secant_iff_exp
#check SK.ray_uniform_pair
#print axioms SK.ray_uniform_pair
#check SK.ray_uniform_physical
#print axioms SK.ray_uniform_physical
#check SK.ray_failure_persists
#print axioms SK.ray_failure_persists
#check SK.ray_selected_contact
#print axioms SK.ray_selected_contact
#check SK.ray_secant_iff_site
#print axioms SK.ray_secant_iff_site
#check SK.ray_bias_current
#print axioms SK.ray_bias_current
#check SK.ray_column_mass
#print axioms SK.ray_column_mass
#check SK.ray_one_bias
#print axioms SK.ray_one_bias
#check SK.ray_current_algebra
#print axioms SK.ray_current_algebra
#check SK.ray_positive_geometry
#print axioms SK.ray_positive_geometry
#check SK.ray_tame
#print axioms SK.ray_tame
#check SK.ray_symmetric
#print axioms SK.ray_symmetric
#check SK.ray_sym_diff
#print axioms SK.ray_sym_diff
#check SK.ray_nonneg
#print axioms SK.ray_nonneg
#check SK.ray_plus
#print axioms SK.ray_plus
#check SK.ray_minus_top
#print axioms SK.ray_minus_top
#check SK.ray_physical_bias
#print axioms SK.ray_physical_bias
#check SK.ray_same_law_slope
#print axioms SK.ray_same_law_slope
#check SK.ray_excess
#print axioms SK.ray_excess
#check SK.ray_terminal_at_zero
#print axioms SK.ray_terminal_at_zero
#check SK.ray_reverse_current
#print axioms SK.ray_reverse_current
#check SK.ray_rank_add
#print axioms SK.ray_rank_add
#check SK.r102_stationary_residual_PSD_of_mean
#print axioms SK.r102_stationary_residual_PSD_of_mean
#check SK.r102_marked_contact_admissible_from_stationary_mean
#print axioms SK.r102_marked_contact_admissible_from_stationary_mean
#check SK.ray_admissible
#print axioms SK.ray_admissible
#check SK.ray_norm_sq
#print axioms SK.ray_norm_sq
#check SK.ray_total_mark_bound
#print axioms SK.ray_total_mark_bound
#check SK.ray_osc_even
#print axioms SK.ray_osc_even
#check SK.ray_osc_literal
#print axioms SK.ray_osc_literal
#check SK.ray_osc_atom
#print axioms SK.ray_osc_atom
#check SK.ray_scaled
#print axioms SK.ray_scaled
#check SK.ray_auxiliary_clock
#print axioms SK.ray_auxiliary_clock
#check SK.ray_total_clock
#print axioms SK.ray_total_clock
#check SK.ray_mass_cap
#print axioms SK.ray_mass_cap
#check SK.ray_attachment_of_common
#print axioms SK.ray_attachment_of_common
#check SK.ray_fixed_positive
#print axioms SK.ray_fixed_positive
#check SK.ray_positive_selection
#print axioms SK.ray_positive_selection
#check SK.ray_pressure_sandwich
#print axioms SK.ray_pressure_sandwich
#check SK.ray_secant_from_attachment
#print axioms SK.ray_secant_from_attachment
#check SK.r102_conj_lsc_at_finite_limit
#print axioms SK.r102_conj_lsc_at_finite_limit
#check SK.r102_original_remove_generic_mark_fixed
#print axioms SK.r102_original_remove_generic_mark_fixed
#check SK.r102_original_mark_removal_preserves_radius
#print axioms SK.r102_original_mark_removal_preserves_radius
#check SK.r102_original_printed_probe_sandwich
#print axioms SK.r102_original_printed_probe_sandwich
#check SK.r102_original_printed_right_secant
#print axioms SK.r102_original_printed_right_secant
#check SK.marked17_transfer
#print axioms SK.marked17_transfer
#check SK.marked17_bath
#print axioms SK.marked17_bath
#check SK.marked17_diagonal
#print axioms SK.marked17_diagonal
#check SK.marked17_array
#print axioms SK.marked17_array
#check SK.marked17_rare_test
#print axioms SK.marked17_rare_test
#check SK.marked17_support_realization
#print axioms SK.marked17_support_realization
#check SK.marked17_support_lift
#print axioms SK.marked17_support_lift
#check SK.marked17_selected_endpoint
#print axioms SK.marked17_selected_endpoint
#check SK.marked17_hierarchy_endpoint
#print axioms SK.marked17_hierarchy_endpoint
#check SK.marked17_annealed_gap
#print axioms SK.marked17_annealed_gap
#check SK.marked17_gap_eventually
#print axioms SK.marked17_gap_eventually
#check SK.marked17_selected_grids
#print axioms SK.marked17_selected_grids
#check SK.marked17_actual_increment_limit
#print axioms SK.marked17_actual_increment_limit
#check SK.marked17_price
#print axioms SK.marked17_price
#check SK.marked17_contact
#print axioms SK.marked17_contact
#check SK.marked17_attached
#print axioms SK.marked17_attached
#check SK.marked17_to_attachment
#print axioms SK.marked17_to_attachment
#check SK.marked17_generic_input
#print axioms SK.marked17_generic_input
#check SK.marked17_printed_secant
#print axioms SK.marked17_printed_secant
