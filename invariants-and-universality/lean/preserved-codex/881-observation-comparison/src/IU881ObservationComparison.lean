import IU881TranslationComparison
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

def updateLaws (n : N M) :=
  ∀ k a : N M, Level k a → ∀ j : N M,
    (∀ E, M.mem E (ActualBorel M) →
      railIntegral (onTape d (flipPosterior d n a j)) d.μ (historyEvent d a E) =
        read M d.μ (markedTest d (marked M a (indexClass d n j)) E)) ∧
    (∀ y : Real M, CutAdd M (refinedBit d n a j 0 y) (refinedBit d n a j 1 y) = CutOne M) ∧
    (∀ y : Real M, M.mem y.v (kernelNames d) → prefixWeight d a y ≠ M.empty →
      CutAdd M (CutMul M (nextCut d a 0 y) (flipPosterior d n (extend a 0) j y))
        (CutMul M (nextCut d a 1 y) (flipPosterior d n (extend a 1) j y)) = flipPosterior d n a j y ∧
      CutAdd M (incrementCost d n j a y) (momentAt d n j a y) =
        nextMean d a (momentAt d n j (extend a 0)) (momentAt d n j (extend a 1)) y ∧
      M.sub (CutMul M (momentAt d n j a y) (digitDistance d n j a y)) (incrementCost d n j a y)) ∧
    ∀ b : N M, b = 0 ∨ b = 1 →
      UnitRail M (refinedBit d n a j b) ∧
      (∀ y : Real M,
        CutMul M (indexWeight d n a j y) (refinedBit d n a j b y) = indexWeight d n (extend a b) j y ∧
        (M.mem y.v (kernelNames d) → prefixWeight d a y ≠ M.empty →
          CutMul M (flipPosterior d n a j y) (refinedBit d n a j b y) =
            CutMul M (nextCut d a b y) (flipPosterior d n (extend a b) j y))) ∧
      ∀ E, M.mem E (ActualBorel M) →
        railIntegral (onTape d (refinedBit d n a j b)) d.μ (markedTest d (marked M a (indexClass d n j)) E) =
          read M d.μ (markedTest d (marked M (extend a b) (indexClass d n j)) E)

theorem update_laws (ad : AD M) (n : N M) : updateLaws d n :=
  fun _ a h j => ⟨fun _ e => flip_unweighted d ad n a j e,refined_one d ad n j h,
    fun _ v u => ⟨posterior_tower d ad n j h v u,conditional_increment d ad n j h v u,
      bayes_distance_bound d ad n j h v u⟩,fun _ t => ⟨refined_unit d ad n j h t,
    fun y => ⟨refined_product d ad n j h t y,fun v u => bayes_step d ad n j h t v u⟩,
    fun _ e => refined_test d ad n j h t e⟩⟩

def bilateralComparison (n : N M) :=
  discretePosterior d n ∧ updateLaws d n ∧
  (∀ j : N M, wordTable M (NumberCuts M) (costMean d n j) ∧
    (∀ k, CutAdd M (SumTo M (wordGraph M (costMean d n j)) k) (momentMean d n j 0) = momentMean d n j k) ∧
    M.sub (CountableCutSum M (wordGraph M (costMean d n j))) (CutOne M)) ∧
  (∀ k h b : N M, Level k h → b = 0 ∨ b = 1 → ∀ E, M.mem E (ActualBorel M) →
    UnitRail M (otherPrediction d n k b) ∧
    railIntegral (otherPrediction d n k b) d.μ (flippedHistory d n h E) =
      read M d.μ (flippedHistory d n (extend h b) E)) ∧
  fullEvent M d.μ (bilateralSet d n) ∧
  ∀ x : Real M, M.mem x.v (bilateralSet d n) →
    M.mem x.v (flipCore d n) ∧
    (∀ j, tendsToCut M (fun k => posteriorPath d n j k x) (indexIndicator d n j x) ∧
      CutSummable M (fun k => costPath d n j k x)) ∧
    (∀ k b, n < k → b = 0 ∨ b = 1 →
      selectedBit d n k b x = selectedBit d n k b (orbitFlip n x)) ∧
    CutSummable M (fun k => distancePath d n (flipIndex d n x) k x) ∧
    CutSummable M (fun k => predictionLoss d n k x)

theorem bilateral_comparison (ad : AD M) (n : N M) : bilateralComparison d n := by
  refine ⟨discrete_posterior d ad n,update_laws d ad n,fun j => ⟨cost_table d ad n j,
    energy_telescope d ad n j,total_energy_bound d ad n j⟩,fun k _ b h t _ e =>
    ⟨other_unit d n k b,other_prediction_test d ad n h t e⟩,bilateral_full d ad n,fun x s => ?_⟩
  have u := ((tapeMeet_spec _ _ _).mp ((bilateral_mem d n x).mp s).1).1
  obtain ⟨v,_,_,p,q⟩ := posterior_core_mem d ad n x u
  exact ⟨v,fun j => ⟨p j,q j⟩,fun _ _ l t => bilateral_refinement d ad t l x s,
    refinement_comparison d ad n x u,prediction_series d ad n x s⟩

def coordinateComparison (a w b : N M) :=
  (∀ x : Real M, lineTranslate a w (toggleBit b) (lineTranslate a w b x) = x) ∧
  (∀ E, M.mem E (ActualBorel M) → M.mem (linePull a w b E) (ActualBorel M) ∧
    read M d.μ (linePull a w b E) = read M d.μ E) ∧
  (∀ k h j : N M, Level k h → j = 0 ∨ j = 1 → ∀ E, M.mem E (ActualBorel M) →
    UnitRail M (linePrediction d a w b k j) ∧
    railIntegral (linePrediction d a w b k j) d.μ (lineHistory d a w b h E) =
      read M d.μ (lineHistory d a w b (extend h j) E)) ∧
  fullEvent M d.μ (lineLive d a w b) ∧
  ∀ x : Real M, M.mem x.v (lineLive d a w b) →
    degree (join d.p x) = degree (join d.p (lineTranslate a w b x)) ∧
    (TLe (observes d x) (observes d (lineTranslate a w b x)) ∧
      TLe (observes d (lineTranslate a w b x)) (observes d x)) ∧
    CutSummable M (tapeDistance d x (lineTranslate a w b x)) ∧
    CutSummable M (fun k => lineLoss d a w b k x)

theorem coordinate_comparison (ad : AD M) (a : N M) (s : 0 < w) (t : b = 0 ∨ b = 1) :
    coordinateComparison d a w b := by
  refine ⟨translate_inverse a s t,fun _ e => line_pull_law d.m a s t e,fun k _ j h r _ e =>
    ⟨line_unit d a k j s t,line_prediction_test d ad a s t h r e⟩,line_live_full d ad a s t,fun x h => ?_⟩
  have v := ((tapeMeet_spec _ _ _).mp h).1
  obtain ⟨_,_,e,g⟩ := translation_comparison d a b s x v
  exact ⟨e,line_live_reductions d a s x h,g,line_series d a s t x v⟩

def binaryComparison :=
  eventKernel d ∧ historyTests d ∧ (∀ n, bilateralComparison d n) ∧
  fullEvent M d.μ (comparisonCore d) ∧
  (∀ x y : Real M, M.mem x.v (comparisonCore d) → IU222FO.TailEq x y →
    M.mem y.v (comparisonCore d) ∧ CutSummable M (tapeDistance d x y)) ∧
  ∀ a w b : N M, 0 < w → b = 0 ∨ b = 1 → coordinateComparison d a w b

/-- Same-model binary predictions for least-live F, the flip experiments
and all coordinate translations. No spectral or block-action assertion. -/
theorem observation_flip_comparison (ad : AD M) (e : obstructs p G B) :
    ∃! μ, ∃ m : NativeFair M μ, binaryComparison (M:=M) ⟨G,B,μ,p,m,e⟩ := by
  obtain ⟨μ,⟨m,v⟩,_⟩ := observation_event_kernel ad e
  let D : HistoryData M := ⟨G,B,μ,p,m,e⟩
  exact ⟨μ,⟨m,v,history_tests D (data_readback D ad),bilateral_comparison D ad,comparison_core_full D ad,
    fun x y h t => ⟨comparison_core_closed D h t,prefix_comparison D x y h t⟩,
    fun a _ _ s t => coordinate_comparison D ad a s t⟩,fun _ h => native_fair_unique h.choose m⟩

end IU881.Freeze
