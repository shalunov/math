import IU881KernelPrefix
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

/-- Fix an observation test E, and vary the raw input event X. -/
def testedMass (E X : M.obj) := railIntegral (kernelSection d X) (observedMass d) E

def testedLaw (E : M.obj) := graphOn M (ActualBorel M) (testedMass d E)

def rawTestLaw (E : M.obj) := restricted M d.μ (obsPull M d.G d.B E)

theorem testedMassV (e : V A f) (x : V A g) :
    V A (fun t => testedMass d (f t) (g t)) :=
  railIntegralV (H:=fun t => kernelSection d (g t)) (observedMass d) e
    (((V.const (kernelGraph d)).rd (RV.view (V.last _)).v).rd x.up.up.up)

theorem testedLawV (e : V A f) : V A (fun t => testedLaw d (f t)) :=
  vgraph (V.const _) (testedMassV d e.up (V.last _))

theorem tested_read (E : M.obj) (x : M.mem X (ActualBorel M)) :
    read M (testedLaw d E) X = testedMass d E X :=
  rd_graph (testedMassV d (V.const E) (V.root M)) x

theorem raw_test_law (u : M.mem E (ActualBorel M)) : FiniteCutLaw M (rawTestLaw d E) :=
  restricted_law (fair_law d.m) (pull_borel d.e u)

theorem raw_test_read (E : M.obj) (x : M.mem X (ActualBorel M)) :
    read M (rawTestLaw d E) X = read M d.μ (TapeMeet M X (obsPull M d.G d.B E)) := by
  rw [rawTestLaw,restricted_read _ _ x,meet_sym]

theorem tested_bound (k : eventKernel d) (u : M.mem E (ActualBorel M)) (x : M.mem X (ActualBorel M)) :
    M.sub (testedMass d E X) (read M (observedMass d) E) :=
  rail_dom (section_unit d k x) (observed_finite d) u

theorem tested_zero (k : eventKernel d) (u : M.mem E (ActualBorel M)) :
    testedMass d E M.empty = M.empty := by
  have a := numerical_zero M
  have l := observed_finite d
  have v := l.1.2 _ u
  have h := (rail_between (section_unit d k (borel_empty M)) l u a a (fun z _ => by
    rw [kernelSection,(section_probability d k z).2.1]
    exact ⟨subId _,subId _⟩)).2
  rw [cutMul_comm a v,cut_mul_zero v] at h
  exact eqSub h (subNil _)

theorem tested_finite (k : eventKernel d) (u : M.mem E (ActualBorel M)) :
    FiniteAdd M (testedMass d E) :=
  ⟨fun v => testedMassV d (V.const E) v,
    fun x => rail_cut (section_unit d k x).r (observed_finite d) u,tested_zero d k u,
    fun x y h => rail_add (section_unit d k x) (section_unit d k y)
      (section_unit d k (borel_union_two x y)) (observed_finite d) u (section_add d k x y h)⟩

theorem tested_maps (k : eventKernel d) (u : M.mem E (ActualBorel M)) :
    Maps M (ActualBorel M) (NumberCuts M) (testedLaw d E) :=
  maps_graph (testedMassV d (V.const E) (V.root M)) (fun _ x => (tested_finite d k u).value x)

theorem tested_prefix (k : eventKernel d) (u : M.mem E (ActualBorel M))
    (b : Maps M M.omega (ActualBorel M) F) (s : DisjointRoster M F) (i : N M) :
    SumTo M (Values M (testedLaw d E) F) i = testedMass d E (PrefixUnion M F i) := by
  have a := law_values (tested_maps d k u) b
  have v := accSum (t:=fun n => testedMass d E (read M F n.v)) a (fun n => by
    rw [values_read,tested_read d E (b.2 _ n.ok)])
  exact accEq v (prefix_acc (tested_finite d k u) b s) (fun _ => rfl) i

theorem tested_countable (k : eventKernel d) (u : M.mem E (ActualBorel M))
    (b : Maps M M.omega (ActualBorel M) F) (s : DisjointRoster M F) :
    read M (testedLaw d E) (RosterUnion M F) = CountableCutSum M (Values M (testedLaw d E) F) := by
  rw [tested_read d E ((actualBorel_sigma M).2.2.2 _ b)]
  apply M.ext
  intro t
  rw [testedMass,section_monotone_integral d k u b s,countableCutSum_has]
  exact exists_congr fun i => by rw [tested_prefix d k u b s]; rfl

/-- A finite law in the raw argument, before comparing any cylinders. -/
theorem tested_law (k : eventKernel d) (u : M.mem E (ActualBorel M)) :
    FiniteCutLaw M (testedLaw d E) := by
  refine ⟨tested_maps d k u,?_,fun X x => ?_,fun _ b s => tested_countable d k u b s⟩
  · rw [tested_read d E (borel_empty M),tested_zero d k u]
  rw [tested_read d E x]
  exact subChain (tested_bound d k u x) (probability_cut_bounded k.1 u)

end IU881.Freeze
