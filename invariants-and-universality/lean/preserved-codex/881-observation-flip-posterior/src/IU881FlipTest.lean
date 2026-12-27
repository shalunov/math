import IU881PosteriorSum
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

theorem flip_tested_posterior (ad : AD M) (n a j : N M) (u : M.mem E (ActualBorel M)) :
    railIntegral (fun z => CutMul M (prefixWeight d a z) (flipPosterior d n a j z))
      (observedMass d) E =
    read M d.μ (TapeMeet M (TapeMeet M (inputCell M a) (indexClass d n j))
      (obsPull M d.G d.B E)) := by
  rw [show (fun z => CutMul M (prefixWeight d a z) (flipPosterior d n a j z)) =
    indexWeight d n a j from funext (posterior_product d ad n a j),meet_assoc]
  exact (observation_tested_event d ad u (index_borel d n j)).2 a

theorem weighted_posterior_rails (ad : AD M) (n a j : N M) :
    UnitRail M (fun z => CutMul M (prefixWeight d a z) (flipPosterior d n a j z)) := by
  rw [show (fun z => CutMul M (prefixWeight d a z) (flipPosterior d n a j z)) =
    indexWeight d n a j from funext (posterior_product d ad n a j)]
  exact index_unit d ad n a j

theorem flip_tested_limit (ad : AD M) (n a j : N M) (u : M.mem E (ActualBorel M)) :
    tendsToCut M (railSum (fun z => CutMul M (prefixWeight d a z) (flipPosterior d n a j z))
      (observedMass d) E)
      (read M d.μ (TapeMeet M (TapeMeet M (inputCell M a) (indexClass d n j))
        (obsPull M d.G d.B E))) := by
  rw [← flip_tested_posterior d ad n a j u]
  exact rail_limit (weighted_posterior_rails d ad n a j) (observed_finite d) u

/-- Exact single-coordinate comparison, including both presentations
of Borel pullback and the unique program chosen on the live pair. -/
def flipExperiment (n : N M) :=
  (∀ X, M.mem X (ActualBorel M) →
    M.mem (flipPull n X) (ActualBorel M) ∧ read M d.μ (flipPull n X) = read M d.μ X ∧
      ∀ z : Real M, M.mem z.v (flipPull n X) ↔ M.mem (orbitFlip n z).v X) ∧
  (∀ X : M.obj, IU822Internal.DiagProb.borel X →
    IU822Internal.DiagProb.borel (liftedFlipPull n X) ∧
    IU862.Native.Bridge.pull M (liftedFlipPull n X) = flipPull n (IU862.Native.Bridge.pull M X) ∧
    (∀ t, M.mem t (liftedFlipPull n X) ↔ IU822Internal.binary t ∧
      M.mem (IU862.Native.Bridge.encode (orbitFlip n (IU862.Native.Bridge.decode M t))) X) ∧
    (∀ Z, IU822Internal.app (lawLift M (translatedFamily M) d.μ) (liftedFlipPull n X) Z ↔
      IU822Internal.app (lawLift M (translatedFamily M) d.μ) X Z)) ∧
  M.mem (flipCore d n) (ActualBorel M) ∧ read M d.μ (flipCore d n) = CutOne M ∧
  Maps M (IU882.C M) M.omega (indexGraph d n) ∧
  Maps M M.omega (ActualBorel M) (indexRoster d n) ∧
  DisjointRoster M (indexRoster d n) ∧ RosterUnion M (indexRoster d n) = IU882.C M ∧
  coreRecovery d n ∧
  ∀ z : Real M,
    read M (indexGraph d n) z.v = (flipIndex d n z).v ∧
    (M.mem z.v (flipCore d n) ↔
      (∃ i, live M d.G d.B i z) ∧ (∃ j, live M d.G d.B j (orbitFlip n z))) ∧
    (M.mem z.v (flipCore d n) →
      degree (join d.p z) = degree (join d.p (orbitFlip n z)) ∧
      (TLe (observes d z) (otherName d n z) ∧ TLe (otherName d n z) (observes d z)) ∧
      Machine.Smallest (Tagged 0 (observes d z) (otherName d n z)) (flipIndex d n z)) ∧
    (¬ M.mem z.v (flipCore d n) → flipIndex d n z = 0) ∧
    ∀ j : N M, read M (indexRoster d n) j.v = indexClass d n j ∧
      (M.mem z.v (indexClass d n j) ↔ flipIndex d n z = j)

theorem flip_experiment (n : N M) : flipExperiment d n := by
  obtain ⟨m,r,s,t⟩ := index_roster d n
  obtain ⟨a,g⟩ := index_graph d n
  exact ⟨fun X x => ⟨flip_borel n x,flip_mass d.m n x,flip_mem n X⟩,
    fun X h => ⟨(lifted_flip_borel n h).1,(lifted_flip_borel n h).2,lifted_flip_mem n X,
      lifted_flip_mass d.m n h⟩,
    flip_core_borel d n,flip_core_full d n,a,m,s,t,flip_recovery d n,
    fun z => ⟨g z,flip_core_mem d n z,fun h => ⟨flip_join_degree _ n z,
      flip_core_reductions d n z h,flip_index_core d n z h⟩,fun h => ite_eq_right h,
      fun j => ⟨r j,index_mem d n j z⟩⟩⟩

end IU881.Freeze
