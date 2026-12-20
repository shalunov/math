module
public import SKRResponseContinuity

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {l : ℕ} {J : Sample n}

def addedFraction (n : ℕ) := 1 / ((n:ℝ)+1)

theorem addedFraction_limit : Tendsto addedFraction atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem add_block (hb : 0 < β) (hn : 0 < n) (p r : Duo n 1) :
    decodeBlock (stitch β p,stitch β r) =
      (1-addedFraction n) • Rblock β p.1 r.1 + addedFraction n • Rblock β p.2 r.2 := by
  have e : decodeBlock (stitch β p,stitch β r) = blend β p r :=
    Lp.ext ((unroll_mem _).coeFn_toLp.trans (EventuallyEq.symm (blend_ae hb.le hn one_pos p r)))
  rw [e,blend,Nat.cast_one,one_smul,smul_add,smul_smul,addedFraction]
  rw [show 1 / ((n:ℝ)+1)*n = 1 - 1 / ((n:ℝ)+1) by field_simp; ring]

theorem block_move (hb : 0 < β) (hn : 0 < n) (p r : Duo n 1) :
    ‖decodeBlock (stitch β p,stitch β r) - Rblock β p.1 r.1‖ ≤ 2 / ((n:ℝ)+1) := by
  rw [add_block hb hn,sub_smul,one_smul,sub_add_eq_add_sub]
  let A := Rblock β p.1 r.1
  let B := Rblock β p.2 r.2
  rw [show A + addedFraction n • B - addedFraction n • A - A = addedFraction n • (B - A) by rw [smul_sub]; abel,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (by unfold addedFraction;positivity : 0 ≤ addedFraction n)]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le B A).trans
    (add_le_add (cross_unit ..) (cross_unit ..))) (by unfold addedFraction;positivity : 0 ≤ addedFraction n)).trans_eq ?_
  unfold addedFraction
  ring

theorem add_moment (hb : 0 < β) (hn : 0 < n) (w : Fin m → Fin d) (z : Fin d → Duo n 1) :
    let y := cloneOriginalSiteMoment β w (fun a => (z a).2) 0
    let v := clone_original_actual_empirical_moment β w (fun a => (z a).1)
    let T := readMany d (stitch β) z
    decodedSite w (lastSpin n) T = y ∧
      (∑ i, decodedSite w i T)/((n+1:ℕ):ℝ) = (1-addedFraction n)*v+addedFraction n*y := by
  intro y v T
  have a (i : Fin n) : decodedSite w (Fin.castAdd 1 i) T =
      cloneOriginalSiteMoment β w (fun a => (z a).1) i := by
    apply Finset.prod_congr rfl
    intro j _
    apply integral_congr_ae
    filter_upwards [mem_unit_clock] with t h
    simp [T,readMany,unrollRail_stitch hb.le _ h,s,spin,tensorSite]
  have b : decodedSite w (lastSpin n) T = y := by
    apply Finset.prod_congr rfl
    intro j _
    apply integral_congr_ae
    filter_upwards [mem_unit_clock] with t h
    simp [T,readMany,unrollRail_stitch hb.le _ h,s,spin,tensorSite,lastSpin]
  refine ⟨b,?_⟩
  rw [Fin.sum_univ_add]
  simp only [a,Fintype.sum_unique,Fin.default_eq_zero,← show lastSpin n = Fin.natAdd n (0 : Fin 1) from rfl,b,Nat.cast_add,Nat.cast_one]
  unfold v clone_original_actual_empirical_moment addedFraction
  field_simp
  ring

-- REPORTS
end SK
end
end
#check SK.addedFraction_limit
#print axioms SK.addedFraction_limit
#check SK.add_block
#print axioms SK.add_block
#check SK.block_move
#print axioms SK.block_move
#check SK.add_moment
#print axioms SK.add_moment
