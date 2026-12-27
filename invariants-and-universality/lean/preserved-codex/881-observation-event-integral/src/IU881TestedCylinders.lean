import IU881TestedLaw
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}

theorem tested_history (k : eventKernel d) (u : M.mem E (ActualBorel M)) (n : N M) (x : Real M) :
    read M (testedLaw d E) (TapeCylinder M n x) =
      lowerIntegral (atWord d (Cyl x n)) (obsPull M d.G d.B E) := by
  have v := native_borel_cylinder n x
  have h := rail_conull d (section_unit d k v).r (history_rails d (Cyl x n)) u
    (names_borel d) k.2.2.2.1 (fun _ a => section_cylinder d k a n x)
  rw [tested_read d E v,testedMass,h,history_rail_integral d _ u]

theorem tested_cylinder (k : eventKernel d) (r : ∀ a, borelReadback (atWord d a))
    (u : M.mem E (ActualBorel M)) (n : N M) (x : Real M) :
    read M (testedLaw d E) (TapeCylinder M n x) = read M (rawTestLaw d E) (TapeCylinder M n x) := by
  rw [tested_history d k u,raw_test_read d E (native_borel_cylinder n x)]
  have h := ((r (Cyl x n)).2.2.2.2 E u).2
  change lowerIntegral (atWord d (Cyl x n)) (obsPull M d.G d.B E) =
    read M d.μ (TapeMeet M (inputCell M (Cyl x n)) (obsPull M d.G d.B E)) at h
  rwa [inputCell_eq] at h

/-- The depth-zero test determines both totals even for null E. -/
theorem tested_total (k : eventKernel d) (r : ∀ a, borelReadback (atWord d a))
    (u : M.mem E (ActualBorel M)) :
    read M (testedLaw d E) (IU882.C M) = read M (rawTestLaw d E) (IU882.C M) ∧
    read M (testedLaw d E) (IU882.C M) = read M (observedMass d) E := by
  have h := tested_cylinder d k r u 0 (zeroTape M)
  rw [tapeCylinder_zero] at h
  refine ⟨h,?_⟩
  rw [h,raw_test_read d E (actualBorel_sigma M).2.1,meet_sym,meet_top (pull_borel d.e u),observed_read d u]

theorem tested_graph_eq (k : eventKernel d) (r : ∀ a, borelReadback (atWord d a))
    (u : M.mem E (ActualBorel M)) : testedLaw d E = rawTestLaw d E := by
  have totals := (tested_total d k r u).1
  apply finite_eq_of_cylinders (tested_law d k u) (raw_test_law d u)
  intro n x
  rcases casesN n with h|_
  · rw [h,tapeCylinder_zero]
    exact totals
  exact tested_cylinder d k r u n x

theorem tested_identity (k : eventKernel d) (r : ∀ a, borelReadback (atWord d a))
    (u : M.mem E (ActualBorel M)) (x : M.mem X (ActualBorel M)) :
    railIntegral (fun y => read M (read M (kernelGraph d) y.v) X) (observedMass d) E =
      read M d.μ (TapeMeet M X (obsPull M d.G d.B E)) := by
  change testedMass d E X = _
  rw [← tested_read d E x,tested_graph_eq d k r u,raw_test_read d E x]

theorem tested_marked (k : eventKernel d) (r : ∀ a, borelReadback (atWord d a))
    (u : M.mem E (ActualBorel M)) (x : M.mem X (ActualBorel M)) (a : N M) :
    railIntegral (fun y => read M (read M (kernelGraph d) y.v) (marked M a X)) (observedMass d) E =
      read M d.μ (marked M a (TapeMeet M X (obsPull M d.G d.B E))) := by
  rw [tested_identity d k r u (marked_borel a x),marked,meet_assoc]
  rfl

end IU881.Freeze
