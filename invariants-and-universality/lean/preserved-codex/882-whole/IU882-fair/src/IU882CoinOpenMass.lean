import IU882CoinClopen
open IU823FO IU16410 IU882 IU821FO Classical
noncomputable section
namespace IU882.Coin
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5500000
set_option maxRecDepth 7000
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M} {r t : Γ → Real M}
variable {P T : Real M → Prop} {B x y z : Real M} {j k m n w : N M}
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
local infixl:70 " *ₘ " => times
variable {μ : M.obj}

theorem roster_borel {F : N M → Real M → Prop} (d : ChoiceDef M F)
    (b : ∀ i, M.mem (event (F i)) (ActualBorel M)) :
    Maps M M.omega (ActualBorel M) (roster F) :=
  maps_of_graph (roster_graph d) (fun _ _ => b _)

theorem open_borel (B : Real M) (j : N M) :
    M.mem (event (OpenAt B j)) (ActualBorel M) :=
  event_open (openR _ _) (openO _ _)

theorem level_borel (B : Real M) (j n : N M) :
    M.mem (event (stage B j n)) (ActualBorel M) :=
  event_open (stageR _ _ _) (stageL _ _ _).overt

theorem open_mass (l : NativeFair M μ) (B : Real M) (j : N M) :
    CutSup M (NumberCuts M) (Values M μ (roster (stage B j))) (read M μ (event (OpenAt B j))) := by
  apply probability_continuity_below l.1 _ _ (roster_borel (stage_def _ _) (level_borel _ _))
    (open_borel _ _)
  · intro i n t x
    rw [roster_read (stage_def B j),roster_read (stage_def B j),
      event_spec (stageR _ _ _),event_spec (stageR _ _ _)]
    exact fun h => ⟨h.1,stage_mono t _ h.2⟩
  intro x
  simp only [event_spec (openR _ _),roster_read (stage_def B j),event_spec (stageR _ _ _),
    covered]
  exact ⟨fun ⟨p,_,h⟩ => ⟨_,p,h⟩,fun ⟨_,p,h⟩ => ⟨p,_,h⟩⟩

theorem capacity_iff (l : NativeFair M μ) (B : Real M) (j : N M) :
    Fair.Capacity B j ↔ M.sub (read M μ (event (OpenAt B j))) (weight 1 j) := by
  change Bound B j ↔ _
  rw [bound_iff]
  have h := open_mass l B j
  constructor
  · intro p
    apply h.2.2 _ (weight_mem _ _)
    intro n
    rw [values_read,roster_read (stage_def _ _),clopen_mass l (stageR _ _ _) (stageL _ _ _)]
    exact (weight_le _ _ _).mpr (p n)
  · intro t n
    have u := h.2.1 n
    rw [values_read,roster_read (stage_def _ _),clopen_mass l (stageR _ _ _) (stageL _ _ _)] at u
    exact (weight_le _ _ _).mp (fun x a => t x (u x a))

theorem budget_iff (l : NativeFair M μ) (O : Real M) (j : N M) :
    Budget O j ↔ M.sub (read M μ (event (fun x => ∃ w : N M,
      M.mem w.v O.v ∧ Cylinder w x))) (weight 1 j) := by
  obtain ⟨B,g⟩ := Fair.wrap O
  have e : (fun x => ∃ w : N M, M.mem w.v O.v ∧ Cylinder w x) = OpenAt B j := by
    funext x; apply propext
    exact exists_congr fun w => and_congr (g j w).symm Iff.rfl
  rw [e,Fair.budget_iff (g j),capacity_iff l]

theorem closed_borel (B : Real M) (j : N M) :
    M.mem (event (fun x => ¬OpenAt B j x)) (ActualBorel M) := by
  rw [event_complement (openR _ _)]
  exact (actualBorel_sigma M).2.2.1 _ (open_borel _ _)

def outside (B : Real M) (j n : N M) (x : Real M) := ¬stage B j n x
theorem outsideD (B : Real M) (j : N M) : ChoiceDef M (outside B j) :=
  fun a b => (stage_def B j a b).neg
theorem outsideR (B : Real M) (j n : N M) : Region M (outside B j n) :=
  fun a => (stageR B j n a).neg

theorem closed_mass (l : NativeFair M μ) (B : Real M) (j : N M) :
    CutInf M (NumberCuts M) (Values M μ (roster (outside B j)))
      (read M μ (event (fun x => ¬OpenAt B j x))) := by
  apply probability_continuity_above l.1 bounded_cut_cancel _ _
    (roster_borel (outsideD _ _) (fun n => event_open (outsideR _ _ _) (stageL _ _ _).neg.overt))
    (closed_borel _ _)
  · intro i n t x
    rw [roster_read (outsideD B j),roster_read (outsideD B j),
      event_spec (outsideR _ _ _),event_spec (outsideR _ _ _)]
    exact fun h => ⟨h.1,fun a => h.2 (stage_mono t _ a)⟩
  intro x
  rw [event_spec (P:=fun x => ¬OpenAt B j x) (fun a => (openR _ _ a).neg)]
  simp only [roster_read (outsideD B j),event_spec (outsideR _ _ _),outside,covered]
  exact ⟨fun h i => ⟨h.1,fun a => h.2 ⟨i,a⟩⟩,fun h => ⟨(h 0).1,fun ⟨i,a⟩ => (h i).2 a⟩⟩

end IU882.Coin
