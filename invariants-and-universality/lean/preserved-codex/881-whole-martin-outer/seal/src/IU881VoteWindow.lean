import IU881WindowCost
import IU863BoardBound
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
open IU821FO (stretch stretch_s stretch_zero Agree)
open Masking Vote Walsh

theorem stretch_six (n : N M) : ordVal (stretch n (sixth M)) = 64 * ordVal n := by
  simp only [sixth,stretch_s,stretch_zero,ord_add]
  grind only

theorem walsh_six (M : Model.{u}) : Walsh.volume (sixth M) = 64 := by
  simp only [sixth,volS,vol0]
  grind only

theorem section_cost (p : NativeFair M μ) (e : smallWindow M μ U (sixth M))
    {C m : N M} (z : Real M) (v : ∀ x, excluded C m z x → OpenAt U 0 x) :
    64 * costOut C m z ≤ Walsh.volume m := by
  have u : Region M (excluded C m z) := excludedR C m z
  have l := excludedL C m z
  have t := slice_small p u l e v
  rw [← stretch_six,period,ord_le] at t
  have b := Walsh.nle.mpr t
  rw [num_stretch,show Walsh.num (pow (sixth M)) = 64 from walsh_six M] at b
  rw [costOut,massSize u l,Walsh.volume]
  exact (show 64 * Walsh.num (size (excluded C m z) m) = Walsh.num (size (excluded C m z) m) * 64
    by grind only).symm ▸ b

theorem joined_window (U : Real M) :
    ∃ V, ∀ a, OpenAt V 0 a ↔ OpenAt U 0 (left a) := by
  refine IU821FO.solo_open (P:=fun a => OpenAt U 0 (left a))
    (fun r => IU821FO.openR _ _ (leftD r)) ?_
  intro a v
  obtain ⟨n,t⟩ := IU821FO.openO U 0 _ v
  exact ⟨ev n,fun _ q => t _ (split_agree q).1⟩

theorem finite_survivor (p : NativeFair M μ) (e : smallWindow M μ U (sixth M))
    {V : Real M} (g : ∀ a, OpenAt V 0 a ↔ OpenAt U 0 (left a)) (z : Real M) (n : N M) :
    ∃ a, Pass V 0 (Walsh.half M) n (join a z) (mask (join a z)) := by
  obtain ⟨m,u,w⟩ := width_all V 0 (Walsh.half M) n
  obtain ⟨C,c⟩ := out_word V 0 u
  obtain ⟨D,l⟩ := accept_word w
  obtain ⟨j,r⟩ := make_rule c l
  have b : 64 * costOut C m z ≤ Walsh.volume m := by
    apply section_cost p e
    intro a q
    have y := (g _).mp (IU821FO.stage_open _ ((c (join a z)).mp q))
    rwa [left_join] at y
  have t := Walsh.levels r b n (.inl rfl) 0
  by_contra neg
  have v (x) : lose D m n 0 z x := by
    intro y
    apply neg
    refine ⟨x,?_⟩
    rw [original]
    exact (l n (.inl rfl) _ _).mp y
  have q : costMiss D m n 0 z = Walsh.volume m := by
    rw [costMiss,massEq m (F:=Walsh.weight (lose D m n 0 z)) (G:=fun _ => 1)
      (fun x => one_yes (v x) _),massC]
    grind only
  rw [q] at t
  have f := vol_pos m
  grind
end IU881.Freeze.Block.Fourier
