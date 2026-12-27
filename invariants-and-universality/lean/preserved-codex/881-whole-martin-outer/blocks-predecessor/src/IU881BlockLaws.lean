import IU881TagAction
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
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
variable {l : N M} {c : N M} {m : Nat} {z : Real M}

def historyLaws (X : M.obj) (j : N M) (m : Nat) :=
  tables (law d X m) ∧ tables (fun _ c => post d X j c) ∧
  (∀ l : N M, (∀ k, CutAdd M (SumTo M (meanRow (charged d X j l m) d.μ (IU882.C M)) k)
    (expectation d (squared d X j l m) 0) = expectation d (squared d X j l m) k) ∧
    M.sub (CountableCutSum M (meanRow (charged d X j l m) d.μ (IU882.C M))) (CutOne M) ∧
    zeroEvent M d.μ (overEvery (charged d X j l m))) ∧
  ∀ k a : N M, Level k a →
    (∀ z, treeSum m a (fun c => raw d m a c z) = CutOne M ∧
      treeSum m a (fun c => law d X m a c z) = CutOne M ∧
      treeSum m a (fun c => CutMul M (raw d m a c z) (post d X j c z)) = post d X j a z ∧
      CutAdd M (energy d X j m a z) (second d X j a z) =
        treeSum m a (fun c => CutMul M (raw d m a c z) (second d X j c z)) ∧
      M.sub (CutMul M (second d X j a z) (errorSum d X m a z)) (energy d X j m a z)) ∧
    (∀ E, M.mem E (ActualBorel M) →
      railIntegral (onTape d (post d X j a)) d.μ (historyEvent d a E) =
        read M d.μ (markedTest d (marked M a X) E) ∧
      treeSum m a (fun c => railIntegral (onTape d (post d X j c)) d.μ (historyEvent d c E)) =
        railIntegral (onTape d (post d X j a)) d.μ (historyEvent d a E) ∧
      CutAdd M (railIntegral (alongHistory d (energy d X j m) k) d.μ (historyEvent d a E))
        (railIntegral (alongHistory d (second d X j) k) d.μ (historyEvent d a E)) =
        railIntegral (alongHistory d (second d X j) (plus k (width M m))) d.μ (historyEvent d a E)) ∧
    ∀ c, belowWord m a c →
      UnitRail M (raw d m a c) ∧ UnitRail M (law d X m a c) ∧
      (∀ E, M.mem E (ActualBorel M) →
        railIntegral (onTape d (raw d m a c)) d.μ (historyEvent d a E) = read M d.μ (historyEvent d c E) ∧
        railIntegral (onTape d (law d X m a c)) d.μ (markedTest d (marked M a X) E) =
          read M d.μ (markedTest d (marked M c X) E)) ∧
      ∀ z, CutMul M (mass d X a z) (law d X m a c z) = mass d X c z ∧
        (mass d X a z = M.empty → mass d X c z = M.empty ∧ law d X m a c z = mesh (width M m)) ∧
        (prefixWeight d c z = M.empty → mass d X c z = M.empty ∧ post d X j c z = defaultBit j) ∧
        CutMul M (post d X j a z) (law d X m a c z) = CutMul M (raw d m a c z) (post d X j c z) ∧
        (post d X j a z ≠ M.empty → law d X m a c z = ratio M (post d X j a z)
          (CutMul M (raw d m a c z) (post d X j c z)))

theorem history_laws (ad : AD M) (p : M.mem X (ActualBorel M)) (j : N M) (m : Nat) :
    historyLaws d X j m :=
  ⟨law_tables d ad p m,post_tables d ad p j,
    fun l => ⟨finite_energy d ad p j l m,mean_bound d ad p j l m,energy_null d ad p j l m⟩,
    fun _ a h => ⟨fun z => ⟨raw_one d ad h m z,law_one d ad p h m z,tower d ad p j h m z,
      variance d ad p j h m z,block_error d ad p j h m z⟩,
      fun _ u => ⟨post_test d ad p j a u,tested_tower d ad p j h m u,step_on_history d ad p j h m u⟩,
      fun c v => ⟨raw_unit d ad h v,law_unit d ad p h v,
        fun _ u => ⟨raw_test d ad h v u,law_test d ad p h v u⟩,
        fun z => ⟨law_product d ad p h v z,law_zero d ad p h v,post_zero d ad p j c,
          bayes d ad p j h v z,bayes_div d ad p j h v⟩⟩⟩⟩

def rosterLaws (l : N M) (m : Nat) (J : N M → M.obj) (I : Real M → N M) :=
  fullEvent M d.μ (core d J l m) ∧
  ∀ x : Real M, M.mem x.v (core d J l m) →
    (∀ j, tendsToCut M (fun i => reading d (J j) j l m i x)
      (if I x = j then CutOne M else M.empty) ∧ CutSummable M (fun i => charged d (J j) j l m i x)) ∧
    CutSummable M (refinementLoss d (J (I x)) l m x)

theorem roster_laws (ad : AD M) (l : N M) (z : 0 < width M m) {J : N M → M.obj} {I : Real M → N M}
    (p : labelled J I) : rosterLaws d l m J I :=
  ⟨core_full d ad p.1 l z,fun x u => ⟨fun j => ⟨converges d ad p x u j,(common d ad p.1 x u).2.2.1 j⟩,
    refinement_series d ad p.1 x u ((p.2 x _).mpr rfl)⟩⟩

end IU881.Freeze.Block
