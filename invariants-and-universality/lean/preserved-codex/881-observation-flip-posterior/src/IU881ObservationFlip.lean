import IU881FlipTest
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
open IU222FO.CertifiedRecoding

/-- An actual table of cuts and of their Borel tests. The kernel read,
the countable sum and the tested product refer to the same index class. -/
def discretePosterior (n : N M) :=
  flipExperiment d n ∧
  Maps M (IU882.C M) (wordRows M (wordRows M (NumberCuts M))) (posteriorGraph d n) ∧
  Maps M M.omega (ActualBorel M) (posteriorTests d n) ∧
  ∀ a : N M,
    UnitRail M (prefixWeight d a) ∧
    DisjointRoster M (indexSlices d n a) ∧ RosterUnion M (indexSlices d n a) = inputCell M a ∧
    (∀ z : Real M,
      (M.mem z.v (kernelNames d) → ∀ k, Level k a → prefixWeight d a z = historyQ d a z) ∧
      read M (read M (posteriorGraph d n) z.v) a.v = posteriorRow d n a z ∧
      Maps M M.omega (NumberCuts M) (posteriorRow d n a z) ∧
      Increasing M (SumBank M (posteriorRow d n a z)) ∧
      CutSup M (NumberCuts M) (SumBank M (posteriorRow d n a z)) (CutOne M) ∧
      CountableCutSum M (posteriorRow d n a z) = CutOne M) ∧
    ∀ j : N M,
      UnitRail M (indexWeight d n a j) ∧ UnitRail M (flipPosterior d n a j) ∧
      UnitRail M (fun z => CutMul M (prefixWeight d a z) (flipPosterior d n a j z)) ∧
      (∀ z : Real M,
        read M (read M (read M (posteriorGraph d n) z.v) a.v) j.v = flipPosterior d n a j z ∧
        (∀ q : QPos M, M.mem z.v (read M (posteriorTests d n) (cp a (cp j (cp q.num q.den))).v) ↔
          cutHas (flipPosterior d n a j z) q) ∧
        (prefixWeight d a z ≠ M.empty → flipPosterior d n a j z =
          ratio M (prefixWeight d a z) (indexWeight d n a j z)) ∧
        (prefixWeight d a z = M.empty → indexWeight d n a j z = M.empty ∧
          flipPosterior d n a j z = if j = 0 then CutOne M else M.empty) ∧
        CutMul M (prefixWeight d a z) (flipPosterior d n a j z) = indexWeight d n a j z) ∧
      ∀ E, M.mem E (ActualBorel M) →
        railIntegral (fun z => CutMul M (prefixWeight d a z) (flipPosterior d n a j z))
          (observedMass d) E =
          read M d.μ (TapeMeet M (TapeMeet M (inputCell M a) (indexClass d n j))
            (obsPull M d.G d.B E))

theorem discrete_posterior (ad : AD M) (n : N M) : discretePosterior d n := by
  obtain ⟨g,u⟩ := posterior_graph d ad n
  obtain ⟨t,l⟩ := posterior_tests d ad n
  refine ⟨flip_experiment d n,g,t,fun a => ?_⟩
  obtain ⟨_,s,r⟩ := index_slices d n a
  exact ⟨prefix_unit d ad a,s,r,
    fun z => ⟨fun v _ h => prefix_on_names d ad v h,(u z a).1,(posterior_row d ad n a z).1,
      posterior_increasing d ad n a z,posterior_sup d ad n a z,posterior_normalized d ad n a z⟩,
    fun j => ⟨index_unit d ad n a j,posterior_unit d ad n a j,weighted_posterior_rails d ad n a j,
      fun z => ⟨(u z a).2 j,fun q => l a j q z,posterior_positive d n a j z,
        posterior_zero d ad n a j z,posterior_product d ad n a j z⟩,
      fun _ h => flip_tested_posterior d ad n a j h⟩⟩

/-- A single original NativeFair law for all internal coordinates,
prefix histories, numerical tags and Borel observation tests. -/
theorem observation_flip_posterior (ad : AD M) (e : obstructs p G B) :
    ∃! μ, ∃ m : NativeFair M μ,
      eventKernel (M:=M) ⟨G,B,μ,p,m,e⟩ ∧ ∀ n : N M,
        discretePosterior (M:=M) ⟨G,B,μ,p,m,e⟩ n := by
  obtain ⟨μ,⟨m,k⟩,_⟩ := observation_event_kernel ad e
  let D : HistoryData M := ⟨G,B,μ,p,m,e⟩
  exact ⟨μ,⟨m,k,discrete_posterior D ad⟩,fun _ h => native_fair_unique h.choose m⟩

end IU881.Freeze
