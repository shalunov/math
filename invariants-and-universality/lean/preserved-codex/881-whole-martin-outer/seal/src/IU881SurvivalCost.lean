import IU881RecordRun
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc mul_one one_mul
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
open IU821FO (Level InCyl Cyl cyl_eq own agreeCyl pow size slice Region Local OpenAt)
open IU863.Labels
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4400000
set_option maxRecDepth 5100
variable {G B μ E X Y Z F L R T : M.obj} {p x z : Real M} {a n w k h l b : N M} {U : Real M}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M)
open Masking Vote Walsh
open IU821FO (stretch stretch_s stretch_zero)

theorem event_local {P : Real M → Prop} (c : Region M P) (s : Local n P) :
    BTest M P := by
  refine ⟨c,local_borel ⟨fun _ t => ((tapeSet_mem c _).mp t).1,n,fun x z u => ?_⟩⟩
  rw [tapeSet_real c,tapeSet_real c]
  exact ⟨s _ _ u,s _ _ (back u)⟩

theorem local_cost (m : NativeFair M μ) {P : Real M → Prop} (c : Region M P) (s : Local n P) :
    amount M μ (tapeSet M P) = density n * ordVal (size P n) := by
  let Q := fun x => ¬P x
  have e := (event_local c s).borel
  have b := (actualBorel_sigma M).2.1
  have d : Region M Q := fun v => (c v).neg
  have h : Local n Q := fun x y u t r => t (s _ _ (back u) r)
  have u : size (fun _ : Real M => True) n = pow n := by
    have a : IU821FO.slice (fun _ : Real M => True) n = Level n := by
      funext i; apply propext
      exact ⟨fun ⟨x,v,_⟩ => ⟨x,v⟩,fun ⟨x,v⟩ => ⟨x,v,trivial⟩⟩
    rw [size,a,(IU821FO.level_count n).value]
  rw [IU821FO.size_add c d s (fun _ t y => y t) (fun _ => iff_of_true trivial (Classical.em _))] at u
  have t : (ordVal (size P n) + ordVal (size Q n)) * density n = 1 := by
    rw [← ord_add,u]; exact density_inverse n
  have y := slice_bound m d h (borel_diff_two b e)
    (fun x r => (clopenDiff_spec _ _ _).mpr ⟨(M.power_spec _ _).mpr x.sub,
      fun w => r ((tapeSet_real c _).mp w)⟩)
  have l := amount_split m b e ((actualBorel_spec _).mp e).1
  rw [amount_top m] at l
  apply le_antisymm
  · grind only
  exact slice_bound m c s e (fun x => (tapeSet_real c x).mpr)

def fourth (M : Model.{u}) := S (S (S (S (0 : N M))))

theorem fourth_volume (M : Model.{u}) : Walsh.volume (fourth M) = 16 := by
  simp only [fourth,Walsh.volS,Walsh.vol0]
  grind only

theorem four_steps (n : N M) : ordVal (stretch n (fourth M)) = 16 * ordVal n := by
  simp only [fourth,stretch_s,stretch_zero,ord_add]
  grind only

theorem fourth_density (M : Model.{u}) : 16 * density (fourth M) = 1 := by
  have e := density_inverse (fourth M)
  rwa [period,pow,four_steps,ord_one,mul_one] at e

theorem cost_transfer (m : NativeFair M μ) {P : Real M → Prop} (c : Region M P) (s : Local n P)
    (t : 16 * Walsh.mass n (Walsh.weight P) ≤ Walsh.volume n) :
    amount M μ (tapeSet M P) ≤ density (fourth M) := by
  have q : Walsh.num (stretch (size P n) (fourth M)) ≤ Walsh.num (pow n) := by
    rw [Walsh.massSize c s] at t
    rw [Walsh.num_stretch,show Walsh.num (pow (fourth M)) = 16 from fourth_volume M]
    exact (show Walsh.num (size P n) * 16 = 16 * Walsh.num (size P n) by grind only).symm ▸ t
  have e := ord_mono (Walsh.nle.mp q)
  rw [four_steps] at e
  have z := mul_le_mul_of_nonneg_right e (step_nonnegative n)
  rw [show ordVal (pow n) * density n = 1 from density_inverse n] at z
  rw [local_cost m c s]
  have j := fourth_density M
  grind only
end IU881.Freeze.Block.Fourier
