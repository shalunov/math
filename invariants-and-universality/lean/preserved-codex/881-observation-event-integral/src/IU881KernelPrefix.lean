import IU881RiseIntegral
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

/-- Evaluation of the previously constructed internal kernel graph. -/
def kernelSection (X : M.obj) (z : Real M) := read M (read M (kernelGraph d) z.v) X

theorem section_probability (k : eventKernel d) (z : Real M) :
    BorelProbability M (read M (kernelGraph d) z.v) :=
  k.2.2.2.2.2.2.1 _ ((M.power_spec _ _).mpr z.sub)

theorem section_unit (k : eventKernel d) (x : M.mem X (ActualBorel M)) :
    UnitRail M (kernelSection d X) :=
  ⟨k.2.2.2.2.2.2.2.2.1 _ x,fun z => probability_cut_bounded (section_probability d k z) x⟩

theorem section_cylinder (k : eventKernel d) {z : Real M} (v : M.mem z.v (kernelNames d))
    (n : N M) (x : Real M) : kernelSection d (TapeCylinder M n x) z = historyQ d (Cyl x n) z :=
  (((k.2.2.2.2.2.2.2.1 z).2.2 v).2.2.2.2.1 n x).2

theorem section_add (k : eventKernel d) (x : M.mem X (ActualBorel M)) (y : M.mem Y (ActualBorel M))
    (h : ∀ t, ¬ (M.mem t X ∧ M.mem t Y)) (z : Real M) :
    kernelSection d (TapeUnion M X Y) z = CutAdd M (kernelSection d X z) (kernelSection d Y z) :=
  probability_add_two (section_probability d k z) x y h

/-- Each internal partial sum is evaluation at the corresponding raw
prefix union. The graph is the same graph as in the earlier kernel. -/
theorem section_prefix (k : eventKernel d) (b : Maps M M.omega (ActualBorel M) F)
    (s : DisjointRoster M F) (n : N M) :
    eventPartial d F n = kernelSection d (PrefixUnion M F n) := by
  funext z
  have p := section_probability d k z
  rw [kernel_read] at p
  have w := law_values p.1 b
  have a := accSum (t:=fun i => read M (eventLaw d z) (read M F i.v)) w (fun _ => values_read _ _ _)
  rw [kernelSection,kernel_read]
  exact accEq a (prefix_acc (law_finite (prob_finite_cut p)) b s) (fun _ => rfl) n

theorem section_rise (k : eventKernel d) (b : Maps M M.omega (ActualBorel M) F)
    (s : DisjointRoster M F) :
    RisingRails M (eventPartial d F) (kernelSection d (RosterUnion M F)) := by
  have f := (actualBorel_sigma M).2.2.2 _ b
  refine ⟨fun i v => eventPartialV d F i v,fun n => ?_,section_unit d k f,?_,?_⟩
  · rw [section_prefix d k b s]
    exact section_unit d k (prefixUnion_borel b n)
  · intro i j h z
    rw [section_prefix d k b s,section_prefix d k b s]
    exact probability_mono (section_probability d k z) (prefixUnion_borel b _)
      (prefixUnion_borel b _) (prefixUnion_chain F h)
  intro z t
  rw [kernelSection,(section_probability d k z).2.2.2 _ b s,kernel_read]
  exact countableCutSum_has _ _

theorem section_monotone_integral (k : eventKernel d) (u : M.mem E (ActualBorel M))
    (b : Maps M M.omega (ActualBorel M) F) (s : DisjointRoster M F) (t : M.obj) :
    M.mem t (railIntegral (kernelSection d (RosterUnion M F)) (observedMass d) E) ↔
      ∃ n, M.mem t (railIntegral (kernelSection d (PrefixUnion M F n)) (observedMass d) E) := by
  rw [(rise_integral d (section_rise d k b s) u).2.2 t]
  exact exists_congr fun i => by rw [section_prefix d k b s]

end IU881.Freeze
