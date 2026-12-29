import RR.LawCoding
open MeasureTheory Filter Set RR.Cube RR.Enum RR.Transport
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open scoped Classical Topology
namespace RR.Laws
noncomputable section

structure Probe where
  f : Point → ℝ
  cont : Continuous f
  bounded : ∀ x, f x ∈ Set.Icc (0:ℝ) 1
def probes (P : ℕ → Probe) : Observables where
  test j := BoundedContinuousFunction.mkOfCompact ⟨(P j).f,(P j).cont⟩
  range j := (P j).bounded

def boxWeight (D : Finset ℕ) (n : ℕ) (x : Point) :=
  ∏ i ∈ D, (clip ((n:ℝ) * Cube.gap x i)).val

theorem gap_cont (i : ℕ) : Continuous (fun x : Point => Cube.gap x i) := by
  have u : Continuous (fun x : Point => (x (ii i)).val) :=
    continuous_subtype_val.comp (continuous_apply _)
  have h := ((continuous_const (y:=(dd i : ℝ))).mul u).add
    (continuous_const (y:=(vv i : ℝ)))
  have g := h.sub (continuous_const (y:=(uu i : ℝ)))
  unfold Cube.gap
  by_cases t : side i = 0
  · simp only [t,ite_true]
    exact g
  simp only [t,ite_false]
  exact g.neg

def boxProbe (D : Finset ℕ) (n : ℕ) : Probe where
  f := boxWeight D n
  cont := continuous_finsetProd D fun i _ =>
    continuous_const.max (continuous_const.min (continuous_const.mul (gap_cont i)))
  bounded x := ⟨Finset.prod_nonneg (fun _ _ => (clip _).property.1),
    (Finset.prod_le_prod₀ (fun _ _ => (clip _).property.1)
      (fun i _ => (clip ((n:ℝ)*Cube.gap x i)).property.2)).trans (by simp)⟩

theorem weight_zero {D : Finset ℕ} {x : Point} (h : x ∉ box D) (n : ℕ) :
    boxWeight D n x = 0 := by
  change ¬∀ i ∈ D, 0 < Cube.gap x i at h
  push Not at h
  obtain ⟨i,t,v⟩ := h
  apply Finset.prod_eq_zero t
  exact max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) v))

theorem weight_one {D : Finset ℕ} {x : Point} (h : x ∈ box D) :
    ∀ᶠ n : ℕ in atTop, boxWeight D n x = 1 := by
  have a : ∀ᶠ n : ℕ in atTop, ∀ i ∈ D, 1 ≤ (n:ℝ)*Cube.gap x i := by
    apply (eventually_all_finite D.finite_toSet).mpr
    intro i u
    have p : 0 < Cube.gap x i := h i u
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (1 / Cube.gap x i))] with n l
    exact (div_le_iff₀ p).mp l
  filter_upwards [a] with n hn
  apply Finset.prod_eq_one
  intro i hi
  simp only [clip,min_eq_left (hn i hi),max_eq_right zero_le_one]

theorem box_mass (μ : Law) (D : Finset ℕ) (p : ℝ) :
    p < (μ : Measure Point).real (box D) ↔
      ∃ n, p < ∫ x, boxWeight D n x ∂(μ : Measure Point) := by
  have g := integral_indicator_one (μ:=(μ : Measure Point)) (box_open D).measurableSet
  rw [← g]
  have u (n : ℕ) : Integrable (boxWeight D n) (μ : Measure Point) :=
    (BoundedContinuousFunction.mkOfCompact (⟨_,(boxProbe D n).cont⟩ : C(Point,ℝ))).integrable _
  constructor
  · intro h
    have t : Tendsto (fun n => ∫ x, boxWeight D n x ∂(μ : Measure Point)) atTop
        (𝓝 (∫ x, (box D).indicator (fun _ => (1:ℝ)) x ∂(μ : Measure Point))) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun i => (u i).aestronglyMeasurable) (integrable_const _)
      · intro n
        filter_upwards with x
        have l : boxWeight D n x ∈ Set.Icc (0:ℝ) 1 := (boxProbe D n).bounded x
        rw [Real.norm_eq_abs,abs_of_nonneg l.1]
        exact l.2
      filter_upwards with x
      apply tendsto_const_nhds.congr'
      by_cases z : x ∈ box D
      · rw [indicator_of_mem z]
        exact (weight_one z).mono fun _ e => e.symm
      rw [indicator_of_notMem z]
      exact Eventually.of_forall fun n => (weight_zero z n).symm
    exact (t.eventually (lt_mem_nhds h)).exists
  rintro ⟨n,t⟩
  apply t.trans_le
  apply integral_mono (u n) ((integrable_const _).indicator (box_open D).measurableSet)
  intro x
  by_cases z : x ∈ box D
  · rw [indicator_of_mem z]
    exact ((boxProbe D n).bounded x).2
  rw [indicator_of_notMem z,weight_zero z]

def boxCode (D : Finset ℕ) (k n : ℕ) := Nat.pair 0 (Nat.pair (Encodable.encode D) (Nat.pair k n))
def suite (G : ℕ → Probe) : Observables :=
  probes fun j => if j.unpair.1 = 0 then
    boxProbe (insert j.unpair.2.unpair.2.unpair.1
      ((Encodable.decode (α:=Finset ℕ) j.unpair.2.unpair.1).getD ∅)) j.unpair.2.unpair.2.unpair.2
    else G j.unpair.2

theorem box_moment (G : ℕ → Probe) (μ : Law) (D : Finset ℕ) (k n : ℕ) :
    moments (suite G) μ (boxCode D k n) =
      ∫ x, boxWeight (insert k D) n x ∂(μ : Measure Point) := by
  simp only [moments,suite,probes,boxCode,Nat.unpair_pair,Encodable.encodek,ite_true]
  rfl

theorem rational_test (q : ℚ) (x : ℝ) :
    ((q.num.toNat : ℕ):ℝ) < q.den * x + ((-q.num).toNat:ℝ) ↔ (q:ℝ) < x := by
  rw [Rat.cast_def,div_lt_iff₀ (by exact_mod_cast q.den_pos : (0:ℝ) < q.den)]
  have h : (q.num.toNat:ℝ) - ((-q.num).toNat:ℝ) = (q.num:ℝ) := by
    exact_mod_cast (show (q.num.toNat:ℤ) - ((-q.num).toNat:ℤ) = q.num by omega)
  rw [← h]
  constructor <;> intro t <;> linarith

theorem box_reduction (G : ℕ → Probe) (μ : ℕ → Law) (e : ℕ) (D : Finset ℕ) (q : ℚ) :
    Reduces (boxTest (μ e : Measure Point) D q) (allCuts (suite G) μ) := by
  let P (X : Record) (k : ℕ) := ∃ n, Nat.pair e (code (boxCode D k n) q.den q.num.toNat
      (-q.num).toNat 0) ∈ X
  have t : Test P := by
    unfold P
    apply test_ex
    exact test_mem fun _ => .pair (.const e) (.pair
      (.pair (.const 0) (.pair (.const _) (.pair .left .right)))
      (.pair (.const _) (.pair (.const _) (.pair (.const _) (.const 0)))))
  refine ⟨_,t,?_⟩
  ext k
  simp only [Set.mem_ofPred_eq,P,allCuts,Nat.unpair_pair,real_low,box_moment,
    rational_test,boxTest,box_mass]

theorem non_atomic {a z : Point} (strict : ¬ Reduces (cuts z) (cuts a))
    {G : ℕ → Probe} {μ : ℕ → Law} (c : Reduces (allCuts (suite G) μ) (cuts a))
    (e : ℕ) : (μ e : Measure Point).real {z} = 0 :=
  no_atom strict (fun D q => (box_reduction G μ e D q).trans c)
end
end RR.Laws
