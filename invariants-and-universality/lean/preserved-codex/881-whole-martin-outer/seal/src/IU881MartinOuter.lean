import IU881PositiveCore
import IU881Obligation

open IU16410 IU823FO Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
open IU863.Labels IU863.Labels.Masking
noncomputable section
universe u
set_option maxHeartbeats 3900000
set_option maxRecDepth 4600

namespace IU881.Freeze.Block.Fourier
variable {M : Model.{u}} (d : HistoryData M)

/-- On the fixed right section, one table decodes the original base. -/
theorem positive_decode (ad : AD M) (h : revealedSystem d) :
    ∃ E, M.mem E (ActualBorel M) ∧ 15 ≤ 16 * amount M d.μ E ∧
      ∀ x : Real M, M.mem x.v E → soundInput d x ∧ soundInput d (shadow d.p x) ∧
        degree (observes d x) = degree (observes d (shadow d.p x)) ∧ TLe d.p (observes d x) := by
  obtain ⟨U,T,n,e,q⟩ := finite_child_table d ad h (roll_list M)
    roll_permutations (ev (Walsh.half M)) (sixth M)
  obtain ⟨V,g⟩ := joined_window U
  obtain ⟨W,a⟩ := labels_set d
  have v := table_run d a g q
  obtain ⟨E,b,t,l⟩ := positive_survivors d.m e g d.p
  refine ⟨E,b,t,fun x hx => ?_⟩
  have f := (l x).mp hx
  obtain ⟨r,s⟩ := pair_domain f
  have y : soundInput d x := (q x (fun j => r ((g _).mpr (by rw [left_join]; exact j)))).1
  have z : soundInput d (shadow d.p x) :=
    (q _ (fun j => s ((g _).mpr (by rw [join_shadow,left_join]; exact j)))).1
  have j := sound_transition d y z (shadow_degree _ _)
  exact ⟨y,z,j,(survivor_decode d a v f).trans (join_le (TLe.refl _) ((degree_eq _ _).mp j).2)⟩

theorem exclude_obstruction (ad : AD M) {p : Real M} {G B : M.obj} (e : obstructs p G B) :
    False := by
  obtain ⟨μ,⟨m,_,_,_,_,h,_⟩,_⟩ := observation_singleton_records ad e
  let d : HistoryData M := ⟨G,B,μ,p,m,e⟩
  obtain ⟨E,b,w,c⟩ := positive_decode d ad h
  have pos : 0 < amount M d.μ E := by grind only
  obtain ⟨x,u⟩ := BorelEvent d.m b pos
  exact sound_excludes d (c x u).1 (c x u).2.2.2
end IU881.Freeze.Block.Fourier

/-- The original same-model singleton obstruction is impossible under internal AD. -/
theorem IU881.Freeze.no_failureCode (M : Model.{u}) (ad : AD M) : ¬ IU881.Freeze.failureCode M := by
  rintro ⟨_,_,_,e⟩
  exact IU881.Freeze.Block.Fourier.exclude_obstruction ad e

/-- §8.8.1, with Martin outermost. This includes both cancellation directions
and rigidity for every internal ultrafilter in the stated interval. -/
theorem printed_martin_outer_factor_8_8_1 (M : Model.{u}) : IU881.Printed M := by
  by_contra h
  obtain ⟨ad,e⟩ := IU881.Freeze.printed_obligation M h
  exact IU881.Freeze.no_failureCode M ad e
