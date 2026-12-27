import IU862Strict

open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4300000
set_option maxRecDepth 6200

/-- The index is a rational code in the internal omega. Only indices in
the unit cut impose a lower bound. The other indices admit the empty set. -/
private def ClosedRequest (M : Model.{u}) (μ E : M.obj) (i : N M) (x : Real M) :=
  let K := ClopenDiff M (C M) (DecodeOpen M x)
  M.sub K E ∧ (M.mem i.v (CutOne M) → M.mem i.v (read M μ K))

private theorem closedRequest_def (μ E : M.obj) :
    IU821FO.ChoiceDef M (ClosedRequest M μ E) := by
  intro Γ A i x di dx
  let K := vClopenDiff (V.const (C M)) (vDecodeOpen dx)
  exact (dSub K (V.const E)).and ((di.v.mem (V.const (CutOne M))).imp
    (di.v.mem ((V.const μ).rd K)))

private theorem tape_double_diff {K : M.obj} (s : M.sub K (C M)) :
    ClopenDiff M (C M) (ClopenDiff M (C M) K) = K := by
  apply M.ext
  intro z
  rw [clopenDiff_spec,clopenDiff_spec]
  exact ⟨fun t => byContradiction (fun n => t.2 ⟨t.1,n⟩),
    fun t => ⟨s _ t,fun p => p.2 t⟩⟩

theorem closed_bank {μ E : M.obj} (ad : AD M)
    (h : ∀ q : QPos M, QLt q (qOne M) →
      ∃ K, M.mem K (ActualBorel M) ∧ ModelOpen M (ClopenDiff M (C M) K) ∧
        M.sub K E ∧ M.sub (RationalCut M q) (read M μ K)) :
    ∃ G, Maps M M.omega (ActualBorel M) G ∧ ∀ i : N M,
      ModelOpen M (ClopenDiff M (C M) (read M G i.v)) ∧ M.sub (read M G i.v) E ∧
        (M.mem i.v (CutOne M) → M.mem i.v (read M μ (read M G i.v))) := by
  have ex (i : N M) : ∃ x, ClosedRequest M μ E i x := by
    by_cases hi : M.mem i.v (CutOne M)
    · obtain ⟨live,lt⟩ := (rationalCut_spec _ _).mp hi
      obtain ⟨q,hq,ltq⟩ := q_dense lt
      obtain ⟨K,hK,o,s,b⟩ := h q ltq
      obtain ⟨x,hx⟩ := open_has_code o
      have e : ClopenDiff M (C M) (DecodeOpen M x) = K := by
        rw [hx]
        exact tape_double_diff ((actualBorel_spec _).mp hK).1
      refine ⟨x,?_⟩
      unfold ClosedRequest
      rw [e]
      exact ⟨s,fun _ => b _ ((rationalCut_spec _ _).mpr ⟨live,hq⟩)⟩
    · obtain ⟨x,hx⟩ := open_has_code
        (show ModelOpen M (C M) from ⟨(clopen_full M).1,tapeLocal_open (clopen_full M).2.choose_spec⟩)
      refine ⟨x,?_,fun a => (hi a).elim⟩
      intro z hz
      rw [hx,clopenDiff_spec] at hz
      exact (hz.2 hz.1).elim
  obtain ⟨w,hw⟩ := IU821FO.real_choice ad (closedRequest_def μ E) ex
  let openBank := ChosenOpenBank M w
  have g : Maps M M.omega (ActualBorel M) openBank := by
    apply maps_of_graph (internal_graph_spec
      (vDecodeOpen (IU821FO.entryD (V.const w) (Num.norm (V.root M)))))
    exact fun _ _ => actualBorel_open (decodeOpen_open _)
  refine ⟨_,complementRoster_maps g,fun i => ?_⟩
  unfold openBank
  rw [complementRoster_read,chosenOpenBank_read]
  refine ⟨?_,hw i⟩
  let O := DecodeOpen M (IU821FO.entry M w i)
  have o : ModelOpen M O := decodeOpen_open _
  exact (tape_double_diff o.1).symm ▸ o

/-- Countable real choice on codes of open complements produces a single
Borel subset of full mass, without choosing arbitrary Borel witnesses. -/
theorem full_of_closed_bank {μ E : M.obj} (ad : AD M) (m : BorelProbability M μ)
    (h : ∀ q : QPos M, QLt q (qOne M) →
      ∃ K, M.mem K (ActualBorel M) ∧ ModelOpen M (ClopenDiff M (C M) K) ∧
        M.sub K E ∧ M.sub (RationalCut M q) (read M μ K)) :
    ∃ B, M.mem B (ActualBorel M) ∧ read M μ B = CutOne M ∧ M.sub B E := by
  obtain ⟨G,g,e⟩ := closed_bank ad h
  have b := (actualBorel_sigma M).2.2.2 G g
  refine ⟨RosterUnion M G,b,?_,?_⟩
  · apply M.ext
    intro z
    refine ⟨probability_cut_bounded m b z,fun hz => ?_⟩
    have a := (positiveQ_spec _).mp ((rationalCut_spec _ _).mp hz).1
    let i : N M := ⟨z,a.1⟩
    have sub : M.sub (read M G i.v) (RosterUnion M G) := fun x hx =>
      (rosterUnion_spec _ _).mpr ⟨((actualBorel_spec _).mp (g.2 _ i.ok)).1 _ hx,i,hx⟩
    exact probability_mono m (g.2 _ i.ok) b sub z ((e i).2.2 hz)
  · intro z hz
    obtain ⟨_,i,hi⟩ := (rosterUnion_spec _ _).mp hz
    exact (e i).2.1 z hi

end IU862.Native.Bridge
end
