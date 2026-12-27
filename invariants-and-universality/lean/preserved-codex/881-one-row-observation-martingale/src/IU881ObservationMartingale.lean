import IU881CellRatio

/-! The exact bounded martingale on the observation-prefix filtration.
The path table uses the observed tape, never a truncation of the input.
The weighted successor equation also holds at every null node. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift IU821FO IU862.Native.Arithmetic IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4700000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {r : Γ → Real M}
         {G B μ : M.obj} {p : Real M} {n w : N M}

def prediction (M : Model.{u}) (G B μ : M.obj) (a w : N M) :=
  ratio M (cellMass M G B μ w) (jointMass M G B μ a w)

theorem predictionV (G B μ : M.obj) (c : Num A i) (d : Num A j) :
    V A (fun t => prediction M G B μ (i t) (j t)) :=
  ratioV (cellMassV G B μ d) (jointMassV G B μ c d)

def priceOn (M : Model.{u}) (G B μ : M.obj) (a : N M) (y : Real M) (n : N M) :=
  prediction M G B μ a (Cyl y n)

theorem priceOnV (G B μ : M.obj) (c : Num A i) (v : RV A r) (d : Num A j) :
    V A (fun t => priceOn M G B μ (i t) (r t) (j t)) :=
  predictionV G B μ c (cylD v d)

theorem adapted_price (G B μ : M.obj) (a : N M) {x y : Real M}
    (t : Agree (observation M G B x) (observation M G B y) n) :
    priceOn M G B μ a (observation M G B x) n =
      priceOn M G B μ a (observation M G B y) n :=
  congrArg (prediction M G B μ a) (cyl_eq t)

theorem cell_price (G B μ : M.obj) (a : N M) (x : Real M)
    (h : Level n w) (c : M.mem x.v (observationCell M G B w)) :
    priceOn M G B μ a (observation M G B x) n = prediction M G B μ a w := by
  rw [observationCell_mem,view_eq,canonical_word h] at c
  rw [c.2]; rfl

def quotientAt (M : Model.{u}) (d l r : M.obj) :=
  M.mem r (NumberCuts M) ∧ M.sub M.empty r ∧ M.sub r (CutOne M) ∧
  CutMul M d r = l ∧ (d = M.empty → l = M.empty ∧ r = M.empty) ∧
  (d ≠ M.empty → ∀ s, M.mem s (NumberCuts M) → M.sub s (CutOne M) → CutMul M d s = l → s = r)

theorem prediction_spec (m : NativeFair M μ) (e : obstructs p G B) (a w : N M) :
    quotientAt M (cellMass M G B μ w) (jointMass M G B μ a w) (prediction M G B μ a w) := by
  have u := cell_bounds m e a w
  exact ⟨ratio_cut _ _ _,fun t h => (M.empty_spec t h).elim,ratio_bounded u,
    ratio_exact u,ratio_zero u,fun h _ => ratio_unique u h⟩

theorem weighted_successor (m : NativeFair M μ) (e : obstructs p G B) (a : N M)
    (h : Level n w) :
    CutMul M (cellMass M G B μ w) (prediction M G B μ a w) =
    CutAdd M (CutMul M (cellMass M G B μ (extend w 0)) (prediction M G B μ a (extend w 0)))
      (CutMul M (cellMass M G B μ (extend w 1)) (prediction M G B μ a (extend w 1))) := by
  have t (v) := (prediction_spec m e a v).2.2.2.1
  rw [t,t,t,joint_splits m e a n w h]

theorem prediction_table (M : Model.{u}) (G B μ : M.obj) (a : N M) :
    wordTable M (NumberCuts M) (prediction M G B μ a) :=
  word_table (predictionV _ _ _ (Num.const a) (Num.norm (V.root M))) (fun _ => ratio_cut _ _ _)

theorem path_table (M : Model.{u}) (G B μ : M.obj) (a : N M) (y : Real M) :
    wordTable M (NumberCuts M) (priceOn M G B μ a y) :=
  word_table (priceOnV _ _ _ (Num.const a) (RV.const y) (Num.norm (V.root M)))
    (fun _ => ratio_cut _ _ _)

def pathGraph (M : Model.{u}) (G B μ : M.obj) (a : N M) :=
  graphOn M (IU882.C M) (fun t => wordGraph M
    (priceOn M G B μ a (observation M G B (view M t))))

theorem path_read (M : Model.{u}) (G B μ : M.obj) (a : N M) (x : Real M) (n : N M) :
    read M (read M (pathGraph M G B μ a) x.v) n.v =
      priceOn M G B μ a (observation M G B x) n := by
  have d : V (base M) (fun t => wordGraph M
      (priceOn M G B μ a (observation M G B (view M t)))) :=
    vgraph (V.const _) (priceOnV _ _ _ (Num.const a) (observationV G B (RV.view (V.root M))).up
      (Num.norm (V.last _)))
  have h : M.mem x.v (IU882.C M) := (M.power_spec _ _).mpr x.sub
  rw [pathGraph,rd_graph d h,view_eq,(path_table _ _ _ _ _ _).2]

def boundedPrices (M : Model.{u}) (G B μ : M.obj) :=
  ∀ a, wordTable M (NumberCuts M) (prediction M G B μ a) ∧
    (∀ y, wordTable M (NumberCuts M) (priceOn M G B μ a y)) ∧
    (∀ x : Real M, ∀ n : N M, read M (read M (pathGraph M G B μ a) x.v) n.v =
      priceOn M G B μ a (observation M G B x) n) ∧
    (∀ w, quotientAt M (cellMass M G B μ w) (jointMass M G B μ a w) (prediction M G B μ a w)) ∧
    splitsMass M (fun w => CutMul M (cellMass M G B μ w) (prediction M G B μ a w))

theorem observation_bounded_martingale (ad : AD M) (e : obstructs p G B) :
    ∃! μ, NativeFair M μ ∧ cellBalance M G B μ ∧ boundedPrices M G B μ := by
  obtain ⟨μ,⟨m,t⟩,u⟩ := observation_cell_balance ad e
  exact ⟨μ,⟨m,t,fun a => ⟨prediction_table _ _ _ _ _,path_table _ _ _ _ _,path_read _ _ _ _ _,
    prediction_spec m e a,fun _ _ h => weighted_successor m e a h⟩⟩,fun ν v => u ν ⟨v.1,v.2.1⟩⟩

end IU881.Freeze
