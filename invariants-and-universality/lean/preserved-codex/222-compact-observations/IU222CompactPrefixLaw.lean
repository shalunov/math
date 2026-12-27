import IU222CompactObservation
import IU222PredictorTailBudget

/-! On coded compact tape sets, upper prefix counts are not just bounds:
    they detect each exact internal dyadic open-cover threshold. -/
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.DigitPredictor
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 6200

theorem compact_open_cover_at_level (W E : Real M) (j k : N M)
    (cov : ∀ x, ¬OpenAt W j x → OpenAt E k x) :
    ∃ n, ∀ x, ¬OpenAt W j x → stage E k n x := by
  apply byContradiction
  intro hn
  let F := fun n x => ¬stage W j n x ∧ ¬stage E k n x
  have f : ChoiceDef M F := fun n x =>
    (stageD (RV.const W) (Num.const j) n x).neg.and
      (stageD (RV.const E) (Num.const k) n x).neg
  have anti' : AntitoneR F := fun _ _ le x a =>
    ⟨fun h => a.1 (stage_mono le x h),fun h => a.2 (stage_mono le x h)⟩
  have loc (n) : Local n (F n) := fun x y d a =>
    ⟨(stageL _ _ _).neg x y d a.1,(stageL _ _ _).neg x y d a.2⟩
  have ne (n) : ∃ x, F n x := by
    apply byContradiction
    intro no
    apply hn
    refine ⟨n,fun x h => byContradiction fun b => ?_⟩
    exact no ⟨x,fun s => h (stage_open _ s),b⟩
  obtain ⟨x,h⟩ := nested f anti' loc ne
  have no (U : Real M) (a : N M) (d : ∀ n, ¬stage U a n x) : ¬OpenAt U a x := by
    intro q
    obtain ⟨n,t⟩ := (covered _ _ _).mp q
    exact d n t
  exact no E k (fun n => (h n).2) (cov x (no W j (fun n => (h n).1)))

theorem compact_thin_iff_prefix_count (W : Real M) (j k : N M) :
    Thin (fun x => ¬OpenAt W j x) k ↔
      ∃ n, stretch (size (fun x => ¬OpenAt W j x) n) k ≤ pow n := by
  let P := fun x => ¬OpenAt W j x
  have p : Region M P := fun x => (openR _ _ x).neg
  constructor
  · rintro ⟨E,b,c⟩
    obtain ⟨n,l⟩ := compact_open_cover_at_level W E j k c
    exact ⟨n,ll (stretch_mono k (size_mono p (stageR _ _ _) n l))
      ((bound_iff _ _).mp b n)⟩
  · rintro ⟨n,h⟩
    exact thin_of_prefix_count p n k h

theorem compact_observation_cell_counts {G : M.obj} {W V o : Real M} {row m : N M}
    (h : ∀ x, ¬OpenAt V row x ↔ ¬OpenAt W 0 x ∧ Observed G o m x) (k : N M) :
    Thin (fun x => ¬OpenAt W 0 x ∧ Observed G o m x) k ↔
      ∃ n, stretch (size (fun x => ¬OpenAt W 0 x ∧ Observed G o m x) n) k ≤ pow n := by
  rw [← show (fun x => ¬OpenAt V row x) = _ from funext fun x => propext (h x)]
  exact compact_thin_iff_prefix_count V row k

end IU222FO.DigitPredictor
