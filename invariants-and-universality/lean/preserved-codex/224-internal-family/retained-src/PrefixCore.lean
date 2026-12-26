import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
namespace InvariantsUniversality.LeastSupports.GoodPrefix
noncomputable section

abbrev Tape := ℕ → Bool
abbrev Rows := ℕ → Tape
variable {n : ℕ} {K : Set Rows}

def splice (p : Fin n → Tape) (t : Rows) (i : ℕ) : Tape :=
  Sum.elim p t ((finSumNatEquiv n).symm i)

theorem front (p : Fin n → Tape) (t : Rows) (i : Fin n) :
    splice p t i = p i := by
  rw [splice, finSumNatEquiv_symm_apply_fin]
  rfl

theorem back (p : Fin n → Tape) (t : Rows) (i : ℕ) :
    splice p t (n + i) = t i := by
  rw [splice, finSumNatEquiv_symm_apply_add_right]
  rfl

theorem splice_measurable (n : ℕ) :
    Measurable (fun z : (Fin n → Tape) × Rows => splice z.1 z.2) := by
  refine measurable_pi_iff.mpr fun i => ?_
  unfold splice
  cases (finSumNatEquiv n).symm i with
  | inl j => exact (measurable_pi_apply j).comp measurable_fst
  | inr j => exact (measurable_pi_apply j).comp measurable_snd

def fiber (K : Set Rows) (p : Fin n → Tape) : Set Rows := splice p ⁻¹' K

theorem measurable_fiber (hK : IsCompact K) (p : Fin n → Tape) :
    MeasurableSet (fiber K p) :=
  hK.isClosed.measurableSet.preimage ((splice_measurable n).comp measurable_prodMk_left)

variable (μ : ℕ → Measure Tape) [∀ i, IsProbabilityMeasure (μ i)]

abbrev tail (μ : ℕ → Measure Tape) [∀ i, IsProbabilityMeasure (μ i)] (n : ℕ) :=
  infinitePi fun i : ℕ => μ (n + i)

theorem tail_map (n : ℕ) :
    (infinitePi μ).map (fun x i => x (n + i)) = tail μ n :=
  map_infinitePi_infinitePi_of_inj (P := μ) (f := (n + ·)) (fun _ _ => Nat.add_left_cancel)

def mass (K : Set Rows) (p : Fin n → Tape) : ℝ≥0∞ := tail μ n (fiber K p)

def Good (K : Set Rows) (p : Fin n → Tape) : Prop := 0 < mass μ K p

theorem measurable_mass (hK : IsCompact K) (n : ℕ) :
    Measurable (fun p : Fin n → Tape => mass μ K p) :=
  measurable_measure_prodMk_left (ν := tail μ n)
    (hK.isClosed.measurableSet.preimage (splice_measurable n))

theorem measurable_good (hK : IsCompact K) (n : ℕ) :
    MeasurableSet {p : Fin n → Tape | Good μ K p} :=
  measurableSet_lt measurable_const (measurable_mass μ hK n)

theorem root_good (hp : 0 < infinitePi μ K) :
    Good μ K (Fin.elim0 : Fin 0 → Tape) := by
  have e : splice (Fin.elim0 : Fin 0 → Tape) = id := by
    funext t i
    simpa only [Nat.zero_add, id_eq] using back (Fin.elim0 : Fin 0 → Tape) t i
  simpa only [Good, mass, fiber, e, preimage_id, tail, Nat.zero_add] using hp

theorem path_mem (hK : IsCompact K) (x : Rows)
    (hg : ∀ n, Good μ K (fun i : Fin n => x i)) : x ∈ K := by
  let C := fun n : ℕ => {y : Rows | ∀ i : Fin n, y i = x i}
  have closed (n) : IsClosed (C n) := by
    unfold C
    rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (continuous_apply i.val) continuous_const
  have nested (n) : K ∩ C (n+1) ⊆ K ∩ C n :=
    fun _ h => ⟨h.1, fun i => h.2 i.castSucc⟩
  have hit (n) : (K ∩ C n).Nonempty := by
    let p := fun i : Fin n => x i
    have hp : 0 < tail μ n (fiber K p) := hg n
    obtain ⟨t, ht⟩ := nonempty_of_measure_ne_zero hp.ne'
    exact ⟨splice p t, ht, front p t⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => K ∩ C n) nested hit (hK.inter_right (closed 0))
    (fun n => hK.isClosed.inter (closed n))
  have eq : y = x := funext fun i =>
    (mem_iInter.mp hy (i+1)).2 ⟨i, Nat.lt_succ_self i⟩
  exact eq ▸ (mem_iInter.mp hy 0).1

end
end InvariantsUniversality.LeastSupports.GoodPrefix
