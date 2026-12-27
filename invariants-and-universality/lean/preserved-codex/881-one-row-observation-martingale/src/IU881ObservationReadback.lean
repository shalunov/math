import IU881Delay

/-! A bounded-convergence witness using actual countably simple integrals.
For every observed open event, including every prefix cell, a single
internal array gives partitions of that event at all delay depths.
The approximants converge simultaneously outside a single null set.
Their cut sums are constant, equal to the fair input-marked mass. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000
variable {G B μ E S X Y F : M.obj} {p : Real M}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}

def wordRows (M : Model.{u}) (Y : M.obj) :=
  M.power (IU862.Native.ProdObj M M.omega Y)

theorem row_in (h : Maps M M.omega Y F) : M.mem F (wordRows M Y) := by
  apply (M.power_spec _ _).mpr
  intro t z
  obtain ⟨s,u,rfl⟩ := (h.1 _).mp z
  exact IU862.Native.pair_mem u (h.2 _ u)

theorem waitedV (G B E : M.obj) (u : Num A i) (v : Num A j) :
    V A (fun t => stopCell M G B (waitFor M G B E (i t)) (j t)) := by
  have d : D A (fun t => firstTest (waitFor M G B E (i t)) (j t)) := by
    apply D.and (levelD v.lo v)
    apply D.and (waitForD _ _ _ u v)
    apply D.allN
    have k := Num.norm (V.last A)
    exact (k.lt v.lo.up).imp (waitForD G B E u.up (cylD (unwordD v).up k)).neg
  exact V.ite d (observationCellV _ _ v) (V.const _)

def delayRow (M : Model.{u}) (G B E : M.obj) (n : N M) :=
  wordGraph M (stopCell M G B (waitFor M G B E n))

theorem delay_rows (e : obstructs p G B) (E : M.obj) :
    wordTable M (wordRows M (ActualBorel M)) (delayRow M G B E) := by
  apply word_table
  · exact vgraph (V.const _) (waitedV G B E (Num.norm (V.root M)).up (Num.norm (V.last _)))
  exact fun n => row_in (stop_table e (waitLocal G B E n)).1

theorem weight_rows (m : NativeFair M μ) (e : obstructs p G B) (E : M.obj) (a : N M) :
    wordTable M (wordRows M (NumberCuts M))
      (fun n => stoppedWeights M G B μ (waitFor M G B E n) a) := by
  apply word_table
  · have j := Num.norm (V.last (base M))
    have t := waitedV G B E (Num.norm (V.root M)).up j
    exact vgraph (V.const _) (vCutOp true ((V.const μ).rd t) (predictionV G B μ (Num.const _) j))
  exact fun n => row_in (stopped_integral m e (waitLocal G B E n) a).1

theorem weighted_row_read (m : NativeFair M μ) (e : obstructs p G B) (E : M.obj) (a n w : N M) :
    read M (stoppedWeights M G B μ (waitFor M G B E n) a) w.v =
      CutMul M (read M μ (read M (delayRow M G B E n) w.v)) (prediction M G B μ a w) := by
  have d : LocalPred M (waitFor M G B E n) := waitLocal _ _ _ _
  rw [stopped_graph m e d,values_read,(stopJoint_table e d a).2,delayRow,(stop_table e d).2,
    stopped_value m e]

def delayedReadback (M : Model.{u}) (G B μ E S : M.obj) (a : N M) :=
  wordTable M (wordRows M (ActualBorel M)) (delayRow M G B E) ∧
  wordTable M (wordRows M (NumberCuts M))
    (fun n => stoppedWeights M G B μ (waitFor M G B E n) a) ∧
  (∀ n, Maps M M.omega (ActualBorel M) (delayRow M G B E n) ∧
    DisjointRoster M (delayRow M G B E n) ∧ RosterUnion M (delayRow M G B E n) = E ∧
    (∀ w : N M, read M (stoppedWeights M G B μ (waitFor M G B E n) a) w.v =
      CutMul M (read M μ (read M (delayRow M G B E n) w.v)) (prediction M G B μ a w)) ∧
    (∀ w : N M, ∀ x : Real M, M.mem x.v (read M (delayRow M G B E n) w.v) →
      delayedPrice M G B μ E a n x = prediction M G B μ a w) ∧
    Maps M M.omega (NumberCuts M) (stoppedWeights M G B μ (waitFor M G B E n) a) ∧
    CountableCutSum M (stoppedWeights M G B μ (waitFor M G B E n) a) = read M μ (marked M a E)) ∧
  (∀ x, wordTable M (NumberCuts M) (fun n => delayedPrice M G B μ E a n x)) ∧
  ∀ x : Real M, M.mem x.v S → M.mem x.v E →
    tendsToCut M (fun n => delayedPrice M G B μ E a n x) (limitPrice M G B μ a (observation M G B x))

theorem readback (m : NativeFair M μ) (e : obstructs p G B) (c : obsCover M G B E E) (a : N M)
    (s : ∀ x : Real M, M.mem x.v S → tendsToCut M (priceOn M G B μ a (observation M G B x))
      (limitPrice M G B μ a (observation M G B x))) :
    delayedReadback M G B μ E S a := by
  refine ⟨delay_rows e E,weight_rows m e E a,fun n => ?_,delayed_table _ _ _ _ _,
    fun x h hx => delay_limit e c hx (s x h)⟩
  have d : LocalPred M (waitFor M G B E n) := waitLocal _ _ _ _
  refine ⟨(stop_table e d).1,stop_disjoint e d,wait_hits e c n,
    weighted_row_read m e E a n,fun w x z => ?_,delay_integral m e c a n⟩
  rw [delayRow,(stop_table e d).2] at z
  exact delay_cell e c μ a z

def observationReadback (M : Model.{u}) (G B μ : M.obj) :=
  ∃ S, M.mem S (ActualBorel M) ∧ read M μ S = CutOne M ∧
    ∀ a, Maps M (IU882.C M) (NumberCuts M) (limitGraph M G B μ a) ∧
      (∀ y : Real M, read M (limitGraph M G B μ a) y.v = limitPrice M G B μ a y ∧
        M.sub (limitPrice M G B μ a y) (CutOne M)) ∧
      (∀ pull q, M.mem (tapeSet M (fun x => cutHas
        (limitPrice M G B μ a (nameAt M G B pull x)) q)) (ActualBorel M)) ∧
      (∀ x : Real M, M.mem x.v S → tendsToCut M (priceOn M G B μ a (observation M G B x))
        (limitPrice M G B μ a (observation M G B x))) ∧
      (∀ E, obsCover M G B E E → delayedReadback M G B μ E S a) ∧
      ∀ w, delayedReadback M G B μ (observationCell M G B w) S a ∧
        ∀ n, CountableCutSum M (stoppedWeights M G B μ
          (waitFor M G B (observationCell M G B w) n) a) = jointMass M G B μ a w

theorem native_readback (m : NativeFair M μ) (e : obstructs p G B) :
    observationReadback M G B μ := by
  obtain ⟨S,b,o,t⟩ := observation_limit m e
  refine ⟨S,b,o,fun a => ⟨(limit_graph _ _ _ _).1,
    fun y => ⟨(limit_graph _ _ _ _).2 y,limit_bound m e a y⟩,
    limit_price_borel e μ a,fun x h => t x h a,fun _ c => readback m e c a (fun x h => t x h a),
    fun w => ⟨readback m e (cell_open e w) a (fun x h => t x h a),
      fun n => (delay_integral m e (cell_open e w) a n).2⟩⟩⟩

theorem observation_martingale_readback (ad : AD M) (e : obstructs p G B) :
    ∃! μ, NativeFair M μ ∧ cellBalance M G B μ ∧ boundedPrices M G B μ ∧
      observationReadback M G B μ := by
  obtain ⟨μ,⟨m,b,c⟩,u⟩ := observation_bounded_martingale ad e
  exact ⟨μ,⟨m,b,c,native_readback m e⟩,fun ν h => u ν ⟨h.1,h.2.1,h.2.2.1⟩⟩

end IU881.Freeze
