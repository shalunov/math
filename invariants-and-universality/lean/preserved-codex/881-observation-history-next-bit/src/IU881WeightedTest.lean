import IU881ScaleLower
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

def historyMass (a : N M) (E : M.obj) := read M d.μ (historyEvent d a E)

theorem historyMass_eq (a : N M) (u : M.mem E (ActualBorel M)) :
    historyMass d a E = read M (aMeasure M d.G d.B d.μ a) E :=
  (aMeasure_read _ _ _ a u).symm

theorem pull_meet (X Y : M.obj) : obsPull M d.G d.B (TapeMeet M X Y) =
    TapeMeet M (obsPull M d.G d.B X) (obsPull M d.G d.B Y) := by
  apply M.ext
  intro t
  simp only [pull_mem,tapeMeet_spec]
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩

theorem history_integral (a : N M) (r : borelReadback (atWord d a)) (u : M.mem E (ActualBorel M)) :
    lowerIntegral (atWord d a) (obsPull M d.G d.B (TapeMeet M E (lawfulSet d))) =
      historyMass d a E := by
  have v : M.mem (lawfulSet d) (ActualBorel M) := (lawful_test d).borel
  have k := (r.2.2.2.2 _ (borel_meet u v)).2
  change lowerIntegral (atWord d a) (obsPull M d.G d.B (TapeMeet M E (lawfulSet d))) =
    read M d.μ (TapeMeet M (inputCell M a) (obsPull M d.G d.B (TapeMeet M E (lawfulSet d)))) at k
  rw [k,pull_meet,← meet_assoc]
  exact (conull_meet d.m (history_borel d a u) (pull_borel d.e v) (lawful_pull_full d)).symm

/-- The constants are genuine bounds on the tested name event. Since
the complement of the lawful names is null, they need only hold there. -/
theorem weighted_test (r : ∀ a, borelReadback (atWord d a))
    (h : Level n a) (k : b = 0 ∨ b = 1) (u : M.mem E (ActualBorel M))
    (l : M.mem L (NumberCuts M)) (s : M.sub L (CutOne M))
    (z : M.mem R (NumberCuts M)) (t : M.sub R (CutOne M))
    (c : ∀ y : Real M, M.mem y.v E → M.sub L (nextCut d a b y) ∧ M.sub (nextCut d a b y) R) :
    M.sub (CutMul M L (historyMass d a E)) (historyMass d (extend a b) E) ∧
    M.sub (historyMass d (extend a b) E) (CutMul M R (historyMass d a E)) := by
  have v : M.mem (lawfulSet d) (ActualBorel M) := (lawful_test d).borel
  have j := pull_borel d.e (borel_meet u v)
  have f (w) (p : M.mem w (obsPull M d.G d.B (TapeMeet M E (lawfulSet d)))) :
      M.sub (CutMul M L (rawPrice (atWord d a) w)) (rawPrice (atWord d (extend a b)) w) ∧
      M.sub (rawPrice (atWord d (extend a b)) w) (CutMul M R (rawPrice (atWord d a) w)) := by
    let y := observation M d.G d.B (view M w)
    obtain ⟨e,o⟩ := (tapeMeet_spec _ _ _).mp ((pull_mem _ _ _ _).mp p).2
    have y0 := history_cut d a y
    have y1 := (next_rails d a b).cut y
    have y2 := next_product d (y:=y) o h k
    rw [cutMul_comm y0 y1] at y2
    obtain ⟨i,q⟩ := c y e
    change M.sub (CutMul M L (historyQ d a y)) (historyQ d (extend a b) y) ∧
      M.sub (historyQ d (extend a b) y) (CutMul M R (historyQ d a y))
    rw [← y2]
    exact ⟨mulRight l y1 y0 i,mulRight y1 z y0 q⟩
  rw [← history_integral d a (r a) u,← history_integral d (extend a b) (r _) u]
  exact ⟨scaled_lower d _ _ j l s (fun w p => (f w p).1),
    scaled_upper d _ _ j z t (fun w p => (f w p).2)⟩

end IU881.Freeze
