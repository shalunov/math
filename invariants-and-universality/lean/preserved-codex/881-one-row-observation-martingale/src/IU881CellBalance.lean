import IU881CellSplit

/-! Values are read from the unique native fair graph. Both tables are
genuine internal graphs on all word codes. The empty observation word
has mass one and the marked mass there has the native dyadic value. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift IU821FO IU862.Native.Arithmetic IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4900000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}
         {G B μ : M.obj} {p : Real M} {n w : N M}

def wordGraph (M : Model.{u}) (f : N M → M.obj) :=
  graphOn M M.omega (fun t => f (asN M t))

def wordTable (M : Model.{u}) (Y : M.obj) (f : N M → M.obj) :=
  Maps M M.omega Y (wordGraph M f) ∧ ∀ w : N M, read M (wordGraph M f) w.v = f w

theorem word_table {Y : M.obj} {f : N M → M.obj} (v : V (base M) (fun t => f (asN M t)))
    (d : ∀ w, M.mem (f w) Y) : wordTable M Y f := by
  refine ⟨maps_graph v (fun _ _ => d _),fun w => ?_⟩
  rw [wordGraph,rd_graph v w.ok,asN_v]

def cellMass (M : Model.{u}) (G B μ : M.obj) (w : N M) :=
  read M μ (observationCell M G B w)

def jointMass (M : Model.{u}) (G B μ : M.obj) (a w : N M) :=
  read M μ (jointCell M G B a w)

theorem cellMassV (G B μ : M.obj) (d : Num A i) :
    V A (fun t => cellMass M G B μ (i t)) :=
  (V.const μ).rd (observationCellV G B d)

theorem jointMassV (G B μ : M.obj) (d : Num A i) (b : Num A j) :
    V A (fun t => jointMass M G B μ (i t) (j t)) :=
  (V.const μ).rd (jointCellV G B d b)

def unitPair (M : Model.{u}) (D L : M.obj) :=
  M.mem D (NumberCuts M) ∧ M.mem L (NumberCuts M) ∧ M.sub M.empty L ∧
  M.sub L D ∧ M.sub D (CutOne M)

theorem cell_bounds (m : NativeFair M μ) (e : obstructs p G B) (a w : N M) :
    unitPair M (cellMass M G B μ w) (jointMass M G B μ a w) := by
  have d := observationCell_borel e w
  have b := jointCell_borel e a w
  exact ⟨m.1.1.2 _ d,m.1.1.2 _ b,fun t h => (M.empty_spec t h).elim,
    probability_mono m.1 b d (fun _ h => ((tapeMeet_spec _ _ _).mp h).2),probability_cut_bounded m.1 d⟩

def splitsMass (M : Model.{u}) (f : N M → M.obj) :=
  ∀ n w, Level n w → f w = CutAdd M (f (extend w 0)) (f (extend w 1))

theorem cell_splits (m : NativeFair M μ) (e : obstructs p G B) :
    splitsMass M (cellMass M G B μ) :=
  fun _ _ d => fork_mass m.1 (observation_fork G B d)
    (observationCell_borel e _) (observationCell_borel e _)

theorem joint_splits (m : NativeFair M μ) (e : obstructs p G B) (a : N M) :
    splitsMass M (jointMass M G B μ a) :=
  fun _ _ d => fork_mass m.1 (joint_fork G B a d) (jointCell_borel e a _) (jointCell_borel e a _)

def emptyWord (M : Model.{u}) := Cyl (zeroTape M) 0

theorem emptyWord_full (M : Model.{u}) (G B : M.obj) :
    observationCell M G B (emptyWord M) = IU882.C M := by
  apply M.ext
  intro t
  rw [observationCell_mem]
  exact ⟨And.left,fun h => ⟨h,fun j l => (lt0 j (by rwa [emptyWord,Cyl,lo_tab] at l)).elim⟩⟩

theorem emptyWord_joint (M : Model.{u}) (G B : M.obj) (a : N M) :
    jointCell M G B a (emptyWord M) = inputCell M a := by
  apply M.ext
  intro t
  rw [jointCell,emptyWord_full,tapeMeet_spec]
  exact ⟨And.left,fun b => ⟨b,((inputCell_spec _ _).mp b).1⟩⟩

open IU822Internal.DiagProb in
def cellBalance (M : Model.{u}) (G B μ : M.obj) :=
  wordTable M (ActualBorel M) (observationCell M G B) ∧
  wordTable M (NumberCuts M) (cellMass M G B μ) ∧
  cellMass M G B μ (emptyWord M) = CutOne M ∧
  splitsMass M (cellMass M G B μ) ∧
  ∀ a, wordTable M (ActualBorel M) (jointCell M G B a) ∧
    wordTable M (NumberCuts M) (jointMass M G B μ a) ∧
    jointMass M G B μ a (emptyWord M) = read M μ (inputCell M a) ∧
    (∃ k, twoPower (lo a).v k ∧
      rationalValue (liftCut M (jointMass M G B μ a (emptyWord M))) (1 : N M).v k) ∧
    splitsMass M (jointMass M G B μ a) ∧
    ∀ w, unitPair M (cellMass M G B μ w) (jointMass M G B μ a w)

theorem native_cell_balance (m : NativeFair M μ) (e : obstructs p G B) :
    cellBalance M G B μ := by
  have i := Num.norm (V.root M)
  refine ⟨word_table (observationCellV G B i) (observationCell_borel e),
    word_table (cellMassV G B μ i) (fun w => m.1.1.2 _ (observationCell_borel e w)),
    ?_,cell_splits m e,fun a => ?_⟩
  · rw [cellMass,emptyWord_full,m.1.2.2.1]
  have r : jointMass M G B μ a (emptyWord M) = read M μ (inputCell M a) := by
    rw [jointMass,emptyWord_joint]
  refine ⟨word_table (jointCellV G B (Num.const a) i) (jointCell_borel e a),
    word_table (jointMassV G B μ (Num.const a) i) (fun w => m.1.1.2 _ (jointCell_borel e a w)),
    r,?_,joint_splits m e a,cell_bounds m e a⟩
  rw [r]
  exact native_fair_cylinder m (lo a) (unword a)

theorem observation_cell_balance (ad : AD M) (e : obstructs p G B) :
    ∃! μ, NativeFair M μ ∧ cellBalance M G B μ := by
  obtain ⟨μ,m,u⟩ := native_fair_existsUnique ad
  exact ⟨μ,⟨m,native_cell_balance m e⟩,fun ν v => u ν v.1⟩

end IU881.Freeze
