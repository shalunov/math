import FirstJump.EstimateReceiver
import FirstJump.Majorants.ReceiverGrid

/-! Adapt conditional seed probabilities to the exact recovery event.
The seed in the majorant tape is the free tail after the prescribed prefix.
The receiver tests the original tape on that prefix cylinder. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Majorants.Internal.L2
universe u
variable {M : Model.{u}}
open Classical RR.Internal Computes Consumer Chart Rounding Cubical Listing.Lottery Listing.Lottery.Shift
open FirstJump.Coding.Internal (Majorant branch branch_post v plan leftTape)
open FirstJump.Scalar.Internal (transform)
open FirstJump.ModelRecovery (target)
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500

variable {E : Real M} {lev row : Fn M} {G : Real M → Fn M} {b₀ : Real M → Real M}

/-- In the receiving order n, selected path, full seed, minimum, test input.
Off the prescribed cylinder this version continues to use the free tail. -/
def clipped (E : Real M) (b₀ : Real M → Real M) (G : Real M → Fn M) (row : Fn M)
    (l : N M) : FirstJump.ModelRecovery.Event M :=
  fun n x s m u => Event E (b₀ x) (Chart.record (G x)) (row n) (join m u) (Exit.tail s l)

theorem clippedD {Γ : Type u} {A : Ctx M Γ} {X S₀ M₀ U : Γ → Real M} {I : Γ → N M}
    (E : Real M) (l : N M) (bd : Listing.Lottery.Shift.Energy.Transform b₀) (gd : Graph G) (r : Inside row)
    (n : Num A I) (x : RV A X) (s : RV A S₀) (m : RV A M₀) (u : RV A U) :
    D A (fun z => clipped E b₀ G row l (I z) (X z) (S₀ z) (M₀ z) (U z)) := by
  have a := (FnV.fixed r).call n
  have y := (m.join u).join (Exit.tailD s (Num.const l))
  have w := trialD E (bd x).up (chartD (gd x)).up a.up (Num.norm (V.last A)) y.up
  exact (D.exN w).congr (fun _ => (event_iff _ _ _ _ _ _).symm)

theorem clipped_cap (t : OpenTrim E lev) (idx : ∀ n, lev (row n) = S n)
    (s : ∀ x, Family E lev (b₀ x) (G x)) (l n : N M) (x seed m : Real M) :
    Thin (clipped E b₀ G row l n x seed m) (S n) := by
  have a := t (b₀ x) (G x) (s x).valid (s x).cube (row n) m (Exit.tail seed l)
  rw [idx] at a
  exact a

/-- The native Coding branch attaches the prefix to the fair tail. -/
theorem clipped_branch (E : Real M) (b₀ : Real M → Real M) (G : Real M → Fn M)
    (row : Fn M) (l n : N M) (x Y m u : Real M) :
    (fun s => clipped E b₀ G row l n x (branch Y s l) m u) =
      Event E (b₀ x) (Chart.record (G x)) (row n) (join m u) := by
  funext s
  rw [clipped,branch_post]

/-- This is the actual comparison target used by EstimateReceiver.Lower.
The transformed point appears even when the tape does not attain a minimum. -/
theorem target_branch (E : Real M) (b₀ : Real M → Real M) (G : Real M → Fn M)
    (row : Fn M) (l n : N M) (x z R Y u : Real M) :
    let w := v (plan (grid G row)) x R
    let a := join (transform (leftTape R) z) u
    (fun s => target (grid G row) (clipped E b₀ G row l) transform x z n R (branch Y s l) u) =
      Event E (b₀ w) (Chart.record (G w)) (row n) a :=
  clipped_branch E b₀ G row l n _ Y _ u

/-- Finite witnesses of the conditional target have their actual Coding
grid bound for all deeper grids and all tapes, before any integration. -/
theorem target_grid (s : ∀ x, Family E lev (b₀ x) (G x)) (row : Fn M)
    (l n : N M) (x z R Y u : Real M) :
    let w := v (plan (grid G row)) x R
    let a := join (transform (leftTape R) z) u
    ∃ P : N M → Real M → Prop, ChoiceDef M P ∧ nested P ∧ (∀ j, Local j (P j)) ∧
      (∀ t, target (grid G row) (clipped E b₀ G row l) transform x z n R
        (branch Y t l) u ↔ ∃ j, P j t) ∧
      ∀ j q, j ≤ q → let i := FirstJump.Coding.Internal.slot q (Cyl a q)
        i < pow q ∧ stretch (size (P j) j) q ≤ stretch (S (grid G row n w q i)) j := by
  let w := v (plan (grid G row)) x R
  let a := join (transform (leftTape R) z) u
  let P := fun j => Fiber E (b₀ w) (Chart.record (G w)) (row n) j a
  have d : ChoiceDef M P := fun j t => trialD E (RV.const _) (RV.const _) (Num.const _) j
    ((RV.const _).join t)
  refine ⟨P,d,fun j _ => trial_mono j (fun _ _ r => r) _,fun j => fiberL _ _ _ _ j _,?_,
    fun _ _ h => grid_fiber s row n w a h⟩
  intro t
  exact (Iff.of_eq (congrFun (target_branch E b₀ G row l n x z R Y u) t)).trans
    (event_iff _ _ _ _ _ _)

/-- The limit comparison also uses the original strict-cut interpretation. -/
theorem target_seed_cap (s : ∀ x, Family E lev (b₀ x) (G x)) (row : Fn M)
    (l n k : N M) (x z R Y u : Real M) :
    let w := v (plan (grid G row)) x R
    let a := join (transform (leftTape R) z) u
    ¬ BoundAt (Chart.record (limit (G w) a)) (coordinate (row n)) 1 1 k →
      Thin (fun t => target (grid G row) (clipped E b₀ G row l) transform x z n R
        (branch Y t l) u) k := by
  intro w a e
  rw [target_branch]
  exact (above_thin _ _ _ _ _ _).mp (fun h => e (bound_above (s w) a h))

/-- The selected charts retain their original conclusions and the stronger
mass bound while supplying exactly the structure consumed by recovery. -/
theorem major_for_receiver (ad : AD M) (e : Inside lev) (t : OpenTrim E lev)
    (gdef : Graph G) (cont : Continuous G) (r : Inside row)
    (idx : ∀ n, lev (row n) = S n) (s : ∀ x, Family E lev (b₀ x) (G x)) :
    Majorant (grid G row) ∧ (∀ x, Conclusion E lev (b₀ x) (G x)) ∧
      ∀ n x q, stretch (Rounding.accum (grid G row n x q) (pow q)) (S n) ≤
        FirstJump.Coding.Internal.mass q :=
  ⟨grid_majorant_succ ad gdef cont r idx s,
    fun x => (major_open ad e t).2.2.2 _ _ (s x),grid_printed_budget idx s⟩

end FirstJump.Majorants.Internal.L2
