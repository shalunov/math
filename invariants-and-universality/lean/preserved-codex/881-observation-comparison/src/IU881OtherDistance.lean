import IU881FlipIntegral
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

def predictionLoss (n k : N M) (x : Real M) :=
  CutAdd M (squareChange M (realised d k 0 x) (otherPrediction d n k 0 x))
    (squareChange M (realised d k 1 x) (otherPrediction d n k 1 x))

theorem realised_unit (k b : N M) : UnitRail M (realised d k b) :=
  ⟨realised_rails d k b,fun _ => next_bound d _ _ _⟩

theorem digit_code (u : Num A i) (v : Num A j) (w : RV A y) :
    V A (fun t => realised d (i t) (j t) (y t)) :=
  nextV d (cylD w u) v (observationV _ _ w)

theorem prediction_loss_code (n : N M) : RailBank M (predictionLoss d n) := by
  intro Γ A i y u v
  have f (b : N M) : Num A (fun t => flipDigit n (i t) b) :=
    Num.cond (u.eq (Num.const _)) (Num.const _) (Num.const b)
  have g (b : N M) := square_change_V (digit_code d u (Num.const b) v)
    (digit_code d u (f b) (orbitFlip_rv n v))
  exact vCutOp false (g 0) (g 1)

theorem prediction_loss_rails (n k : N M) : CutRails M (predictionLoss d n k) :=
  ((realised_unit d k 0).change (other_unit d n k 0)).r.add
    ((realised_unit d k 1).change (other_unit d n k 1)).r

theorem prediction_loss_bound (n k : N M) (x : Real M) :
    M.sub (predictionLoss d n k x) (RationalCut M (qAdd (qOne M) (qOne M))) := by
  have f (b : N M) := (realised_unit d k b).change (other_unit d n k b)
  rw [← cut_add_rational]
  exact cut_add_mono ((f 0).r.cut x) ((f 1).r.cut x) (cutOne_mem M) (cutOne_mem M) ((f 0).b x) ((f 1).b x)

theorem prediction_series (ad : AD M) (n : N M) (x : Real M) (s : M.mem x.v (bilateralSet d n)) :
    CutSummable M (fun k => predictionLoss d n k x) := by
  have y : wordTable M (NumberCuts M) (fun k => predictionLoss d n k x) :=
    word_table (prediction_loss_code d n (Num.norm (V.root M)) (RV.const x))
      (fun k => (prediction_loss_rails d n k).cut x)
  apply eventual_sum_comparison y _ (fun k => prediction_loss_bound d n k x)
    (comparison_series d ad n x s) (S n) (qOne M)
  intro k t
  have e := (ne_of_lt (Sle.mp t)).symm
  have h : predictionLoss d n k x = changeVector d n k x := by
    simp only [predictionLoss,otherPrediction,flipDigit,ite_eq_right e,changeVector]
  rw [h]
  exact subChain (show M.sub (CutMul M (CutOne M) (changeVector d n k x)) (changeVector d n k x)
    from by rw [unitMul (change_cut d n k x).1]; exact subId _) (subId _)

end IU881.Freeze
