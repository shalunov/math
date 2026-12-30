import FirstJump.Majorants.EstimateAdapter
import FirstJump.Internal.Shifted

/-! The actual selection reserves row zero. On the original coding plan the
receiver's test n therefore uses grid row S n. No shift of the plan or of
the tested vertex is involved in selected_target_grid. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Majorants.Internal.L2
universe u
variable {M : Model.{u}}
open Classical RR.Internal Computes Consumer Chart Rounding Cubical Listing.Lottery Listing.Lottery.Shift
open FirstJump.Coding.Internal (v plan leftTape)
open FirstJump.Scalar.Internal (transform)
open FirstJump.ModelRecovery (target)
open FirstJump.Internal.Shifted (Selection tables chartRow conditioned conditioned_inverse
  Raw Row successful_row raw_exact raw_price present level)
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {E : Real M} {F : Real M → M.obj} {d : N M} {f β C τ μ : Real M → Real M}

/-- Use Shifted's original clipped open simulation on all full seeds.
This preserves the row semantics even outside the prescribed cylinder. -/
def selected_event (β C : Real M → Real M) (d : N M) : FirstJump.ModelRecovery.Event M :=
  fun n x s m u => Raw (β x) (C x) m u (hi (lo d)) n s

theorem selected_match (h : Selection F E d f β C τ μ) (x s r : Real M)
    (ok : Row (β x) (C x) (μ x) r (lo d) s) (n : N M) (u : Real M) :
    selected_event β C d n x s (μ x) u ↔
      level (join (present (β x) (C x) s) (μ x)) (hi (lo d)) n u := by
  have co := (h.analytic x).chart
  rw [h.chart] at co
  exact raw_exact co ok.1 (ok.2 n).2.2

theorem selected_fiber (h : Selection F E d f β C τ μ) (n : N M) (x m u : Real M) :
    (fun s => selected_event β C d n x (conditioned (hi d) s) m u) =
      Event E (β x) (Chart.record (tables C x)) (chartRow d (S n)) (join m u) := by
  funext s
  apply propext
  rw [h.events.event (h.family x).valid,successful_row,h.chart]
  rfl

theorem selected_on_prefix (h : Selection F E d f β C τ μ) (n : N M) (x s m u : Real M)
    (pre : Agree (sample (hi d)) s (lo (hi d))) :
    selected_event β C d n x s m u ↔
      clipped E β (tables C) (fun j => chartRow d (S j)) (lo (hi d)) n x s m u := by
  have e := congrFun (selected_fiber h n x m u) (Exit.tail s (lo (hi d)))
  rw [conditioned_inverse pre] at e
  exact Iff.of_eq e

theorem selected_target_grid (h : Selection F E d f β C τ μ)
    (n : N M) (x z R u : Real M) :
    let H := grid (tables C) (chartRow d)
    let w := v (plan H) x R
    let a := join (transform (leftTape R) z) u
    ∃ P : N M → Real M → Prop, ChoiceDef M P ∧ nested P ∧ (∀ j, Local j (P j)) ∧
      (∀ t, target H (selected_event β C d) transform x z n R
        (conditioned (hi d) t) u ↔ ∃ j, P j t) ∧
      ∀ j q, j ≤ q → let i := FirstJump.Coding.Internal.slot q (Cyl a q)
        i < pow q ∧ stretch (size (P j) j) q ≤ stretch (S (H (S n) w q i)) j := by
  let H := grid (tables C) (chartRow d)
  let w := v (plan H) x R
  let a := join (transform (leftTape R) z) u
  let P := fun j => Fiber E (β w) (Chart.record (tables C w)) (chartRow d (S n)) j a
  have p : ChoiceDef M P := fun j t => trialD E (RV.const _) (RV.const _) (Num.const _) j
    ((RV.const _).join t)
  refine ⟨P,p,fun j _ => trial_mono j (fun _ _ r => r) _,fun j => fiberL _ _ _ _ j _,?_,
    fun _ _ c => grid_fiber h.family (chartRow d) (S n) w a c⟩
  intro t
  exact (Iff.of_eq (congrFun (selected_fiber h n w (transform (leftTape R) z) u) t)).trans
    (event_iff _ _ _ _ _ _)

theorem selected_target_seed_cap (h : Selection F E d f β C τ μ)
    (n k : N M) (x z R u : Real M) :
    let H := grid (tables C) (chartRow d)
    let w := v (plan H) x R
    let a := join (transform (leftTape R) z) u
    ¬ BoundAt (Chart.record (limit (tables C w) a)) (coordinate (chartRow d (S n))) 1 1 k →
      Thin (fun t => target H (selected_event β C d) transform x z n R
        (conditioned (hi d) t) u) k := by
  intro H w a e
  change Thin (fun t => selected_event β C d n w (conditioned (hi d) t)
    (transform (leftTape R) z) u) k
  rw [selected_fiber h]
  exact (above_thin _ _ _ _ _ _).mp (fun y => e (bound_above (h.family w) a y))

theorem selected_grid_budget (h : Selection F E d f β C τ μ) (n : N M) (x : Real M) (q : N M) :
    stretch (Rounding.accum (grid (tables C) (chartRow d) (S n) x q) (pow q)) (S n) ≤
      FirstJump.Coding.Internal.mass q :=
  grid_printed_budget (row:=fun j => chartRow d (S j))
    (fun j => FirstJump.Internal.Shifted.lev_chartRow d (S j)) h.family n x q

end FirstJump.Majorants.Internal.L2
