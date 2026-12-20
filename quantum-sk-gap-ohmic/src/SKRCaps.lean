module
public import SKRRadius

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

def blockCompletion (A : FullBlocks) : CloneRetained := (A, Classical.choice testTableNonempty)

def radiusCut (hb : 0 < β) (j : ℕ) (t : ℝ) : Set FullBlocks :=
  {A | ∀ c ∈ cloneDualRadiusCandidates hb (blockCompletion A) j, c ≤ t}

theorem radius_iff (hb : 0 < β) (x : CloneRetained) (j : ℕ) (t : ℝ) :
    x.1 ∈ radiusCut hb j t ↔ ∀ c ∈ cloneDualRadiusCandidates hb x j, c ≤ t := Iff.rfl

theorem cut_closed (hb : 0 < β) (j : ℕ) (t : ℝ) : IsClosed (radiusCut hb j t) := by
  let f (m : ℕ) (r : Fin m ↪ ℕ) (v : Fin m → ℝ) (A : FullBlocks) :=
    2 * dualPair hb (blockCompletion A) j r v -
      reflectPanelQuad v (dualMatrix hb (blockCompletion A) r)
  have e : radiusCut hb j t = ⋂ (m : ℕ) (r : Fin m ↪ ℕ) (_ : ∀ i, r i ≠ j)
      (v : Fin m → ℝ), {A | f m r v A ≤ t} := by
    ext A
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    constructor
    · exact fun h m r a v => h _ ⟨m,r,a,v,rfl⟩
    · rintro h c ⟨m,r,a,v,rfl⟩
      exact h m r a v
  rw [e]
  refine isClosed_iInter fun m => isClosed_iInter fun r => isClosed_iInter fun _ =>
    isClosed_iInter fun v => isClosed_le ?_ continuous_const
  unfold f dualPair reflectPanelQuad dualMatrix cloneRetainedScalar blockCompletion
  refine continuous_const.mul (continuous_finsetSum _ fun _ _ => by fun_prop) |>.sub
    (continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => ?_)
  dsimp only
  split <;> fun_prop

theorem cut_shift (hb : 0 < β) (r : ℕ ↪ ℕ) (j : ℕ) (t : ℝ) :
    radiusCut hb (r j) t ⊆ shiftBlocks r ⁻¹' radiusCut hb j t := by
  rintro A h c ⟨m,p,u,v,rfl⟩
  exact h _ ⟨m,p.trans r,fun i => r.injective.ne (u i),v,rfl⟩

theorem cut_mass (h : retainedAlong hg hb N i ρ) (a j : ℕ) (t : ℝ) :
    (ρ.toMeasure.map Prod.fst) (radiusCut hb a t) ≤ (ρ.toMeasure.map Prod.fst) (radiusCut hb j t) := by
  let r := (Equiv.swap a j).toEmbedding
  have s := cut_shift hb r j t
  rw [show r j = a from Equiv.swap_apply_right a j] at s
  exact (measure_mono s).trans_eq ((block_preserving h r).measure_preimage
    (cut_closed hb j t).measurableSet.nullMeasurableSet)

theorem cut_shift_ae (h : retainedAlong hg hb N i ρ) (r : ℕ ↪ ℕ) (j : ℕ) (t : ℝ) :
    ∀ᵐ A ∂ρ.toMeasure.map Prod.fst, shiftBlocks r A ∈ radiusCut hb j t →
      A ∈ radiusCut hb (r j) t := by
  have b := (block_preserving h r).measure_preimage (cut_closed hb j t).measurableSet.nullMeasurableSet
  have e := ae_eq_of_subset_of_measure_ge (cut_shift hb r j t)
    (b.trans_le (cut_mass h j (r j) t)) (cut_closed hb _ _).measurableSet.nullMeasurableSet
    (measure_ne_top _ _)
  filter_upwards [e] with A hA
  exact fun k => (iff_of_eq hA).mpr k

-- REPORTS
end SK
end
end
#check SK.radius_iff
#print axioms SK.radius_iff
#check SK.cut_closed
#print axioms SK.cut_closed
#check SK.cut_shift
#print axioms SK.cut_shift
#check SK.cut_mass
#print axioms SK.cut_mass
#check SK.cut_shift_ae
#print axioms SK.cut_shift_ae
