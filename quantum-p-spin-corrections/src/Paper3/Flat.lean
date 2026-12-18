module

public import Paper3.Latest
@[expose] public section

noncomputable section
open MeasureTheory Finset
namespace Paper3
variable {n p : ℕ}
abbrev Slots (q : Profile n) := Σ i : Fin n, Fin (2*q i)
def flatten (q : Profile n) (u : Locations q) (a : Slots q) := u a.1 a.2
def nest (q : Profile n) (v : Slots q → ℝ) : Locations q := fun i j => v ⟨i,j⟩

theorem flat_meas (q : Profile n) : Measurable (flatten q) :=
  measurable_pi_lambda _ fun a => (measurable_pi_apply a.2).comp (measurable_pi_apply a.1)
theorem nest_meas (q : Profile n) : Measurable (nest q) :=
  measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem flat_law (L : ℝ) (q : Profile n) :
    (boxes L q).map (flatten q) = Latest.rect (Slots q) L := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (flat_meas q) (MeasurableSet.univ_pi hs)]
  have hpre : flatten q ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun i : Fin n => Set.univ.pi fun j => s ⟨i,j⟩ := by
    ext u; simp [flatten]; exact ⟨fun h i j => h ⟨i,j⟩,fun h a => h a.1 a.2⟩
  rw [hpre, boxes, Measure.pi_pi, Fintype.prod_sigma]
  apply prod_congr rfl
  intro i _
  unfold cube; rw [Measure.pi_pi]; rfl

def flatReward (L : ℝ) (g : Couplings n p) (x : Spin n) (q : Profile n)
    (v : Slots q → ℝ) := Real.exp (action L g (pack x q (nest q v)))
theorem flat_meas_exp (L : ℝ) (g : Couplings n p) (x : Spin n) (q : Profile n) :
    Measurable (flatReward L g x q) :=
  (measurable_action g L).exp.comp ((pack_meas x q).comp (nest_meas q))

theorem flat_integral (L : ℝ) (g : Couplings n p) (x : Spin n) (q : Profile n) :
    rewardBox L g x q = ∫ v, flatReward L g x q v ∂Latest.rect (Slots q) L := by
  rw [← flat_law, integral_map (flat_meas q).aemeasurable
    (flat_meas_exp L g x q).aestronglyMeasurable]
  rfl

theorem reward_last {L : ℝ} (hL : 0 ≤ L) (g : Couplings n p) (x : Spin n)
    (q : Profile n) [Nonempty (Slots q)] [ord : LinearOrder (Slots q)] :
    letI : DecidableEq (Slots q) := ord.toDecidableEq
    rewardBox L g x q =
    ∑ a : Slots q, ∫ s in (0:ℝ)..L, ∫ v, flatReward L g x q (Function.update v a s)
      ∂Latest.rest s a := by
  have : IsFiniteMeasure (Latest.rect (Slots q) L) := by unfold Latest.rect; infer_instance
  rw [flat_integral]
  refine Latest.cube_last (ι:=Slots q) hL (flatReward L g x q) (flat_meas_exp L g x q) ?_
  apply Integrable.of_bound (flat_meas_exp L g x q).aestronglyMeasurable (Real.exp (‖U g‖ * L))
  exact Filter.Eventually.of_forall fun v => by
    rw [flatReward,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
    exact (le_abs_self _).trans (action_bound g _ hL)
end Paper3
