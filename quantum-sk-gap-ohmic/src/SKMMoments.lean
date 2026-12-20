module
public import SKMDiscount

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}
variable {M B A : BTable} {c : Pattern m l}
variable {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
variable {F : ℝ → P → ℝ} {f : ℝ → ℝ}

def lossMom (μ : Measure P) (F : ℝ → P → ℝ) : BTable :=
  fun j y => ∫ p, lossY (-F y p)^j ∂μ

def fixedMom (f : ℝ → ℝ) : BTable := fun j y => lossY (-f y)^j

def lossPin (μ : Measure P) (d : ℝ) (F : ℝ → P → ℝ) : BTable :=
  fun j y => primY d j (-logBranch μ d F y) - ∫ p, primY d j (-F y p) ∂μ

theorem loss_tame {S : Type} [MeasurableSpace S] {g : S → ℝ}
    (u : Measurable g) (b : ∀ x, -g x ∈ Set.Icc 0 L) (j : ℕ) :
    Tame (fun x => lossY (-g x)^j) ∧ ∀ x, |lossY (-g x)^j| ≤ lossY L ^ j := by
  have a (x) : |lossY (-g x)^j| ≤ lossY L ^ j := by
    have p := loss_range (b x)
    rw [abs_of_nonneg (pow_nonneg p.1 _)]
    exact pow_le_pow_left₀ p.1 p.2 _
  exact ⟨⟨by unfold lossY;fun_prop,_,a⟩,a⟩

theorem loss_nice (h : boundedBranch L F) (μ : Measure P) [IsProbabilityMeasure μ] :
    niceCell (lossMom μ F) ∧ geoCell (lossY L) (lossMom μ F) := by
  have w (j) := loss_tame h.1 (fun z => h.2 z.1 z.2) j
  exact ⟨fun j => tame_avg (w j).1 μ,fun j y _ => mark_expect_bound
    (Eventually.of_forall fun p => (w j).2 (y,p))⟩

theorem fixed_nice (m : Measurable f) (b : ∀ y, -f y ∈ Set.Icc 0 L) :
    niceCell (fixedMom f) ∧ geoCell (lossY L) (fixedMom f) :=
  ⟨fun j => (loss_tame m b j).1,fun j y _ => (loss_tame m b j).2 y⟩

theorem pin_nice (h : boundedBranch L F) (hd : 0 ≤ d) (μ : Measure P) [IsProbabilityMeasure μ] :
    niceCell (lossPin μ d F) ∧ ∀ j y, |lossPin μ d F j y| ≤ 2*L*lossY L^j := by
  have v := branch_meas μ h.1 d
  have w := branch_bounds h hd μ
  constructor
  · intro j
    exact tame_sub ⟨(prim_cont d j).measurable.comp v.neg,_,fun y => prim_bound hd (w y) j⟩
      (tame_avg (F:=fun z => primY d j (-F z.1 z.2))
        ⟨(prim_cont d j).measurable.comp h.1.neg,_,fun p => prim_bound hd (h.2 p.1 p.2) j⟩ μ)
  intro j y
  unfold lossPin
  refine (abs_sub ..).trans ?_
  have g : |∫ p, primY d j (-F y p) ∂μ| ≤ L*lossY L^j :=
    mark_expect_bound (Eventually.of_forall fun p => prim_bound hd (h.2 y p) j)
  linarith [prim_bound hd (w y) j]

theorem loss_primitive (h : boundedBranch L F) (hd : 0 ≤ d)
    (μ : Measure P) [IsProbabilityMeasure μ] :
    primitiveCell d (lossMom μ F) (fixedMom (logBranch μ d F)) (lossPin μ d F) := by
  refine ⟨(loss_nice h μ).1,(fixed_nice (branch_meas μ h.1 d) (branch_bounds h hd μ)).1,
    (pin_nice h hd μ).1,fun y => sub_eq_zero.mpr (prim_mean h hd μ y),?_⟩
  intro j hj y
  have w (n) : Integrable (fun p => primY d n (-F y p)) μ :=
    tame_int ⟨(prim_cont d n).measurable.comp (show Tame (F y) from tame_row (branch_tame h) y).1.neg,
      _,fun p => prim_bound hd (h.2 y p) _⟩
  have z : (j:ℝ) ≠ 0 := (Nat.cast_pos.mpr hj).ne'
  unfold fixedMom lossMom lowerT payT shareT lossPin
  simp_rw [prim_rec d _ j hj]
  rw [integral_sub ((w _).const_mul _) ((w _).const_mul _),
    integral_const_mul,integral_const_mul]
  field_simp
  ring

-- REPORTS
end SK
end
end
#check SK.loss_tame
#print axioms SK.loss_tame
#check SK.loss_nice
#print axioms SK.loss_nice
#check SK.fixed_nice
#print axioms SK.fixed_nice
#check SK.pin_nice
#print axioms SK.pin_nice
#check SK.loss_primitive
#print axioms SK.loss_primitive
