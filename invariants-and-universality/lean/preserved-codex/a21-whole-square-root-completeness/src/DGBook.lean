import DGBranch

/-! Selecting the alternative instructions before the phase and
denominator recursion. The choice factors through finite tree histories. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open TraceGauge
variable {T S : Trees} {n d : ℕ}

theorem prefix_present (h : through S T n) (t : ℕ) (g : Branch.Vector) :
    present S n t g ↔ present T n t g := by
  have hh : seen (cut (bits S) (active S n+1)) t = seen (cut (bits T) (active T n+1)) t := by
    ext u
    rw [observed_at,observed_at]
    exact and_congr_right fun _ =>
      ⟨fun ⟨i,hi,he⟩ => ⟨i,hi,(h i hi).symm.trans he⟩,
       fun ⟨i,hi,he⟩ => ⟨i,hi,(h i hi).trans he⟩⟩
  unfold present Visible
  rw [hh]

theorem prefix_rep (h : through S T n) (x : Trace n (d+1)) :
    orbitRep S x = orbitRep T x := by
  have eq (g : Branch.Vector) : shiftAt S n (d+1) g = shiftAt T n (d+1) g := by
    funext i z
    rw [shiftAt,shiftAt,h z.val z.isLt]
  have he : orbit S x = orbit T x := by
    ext y
    change (∃ g, present S n d g ∧ y = x+shiftAt S n (d+1) g) ↔ _
    simp only [prefix_present h,eq]
    rfl
  unfold orbitRep
  exact congrArg (fun U : {s : Set (Trace n (d+1)) // s.Nonempty} => Classical.choose U.property)
    (Subtype.ext (show (⟨orbit S x,⟨x,orbit_self S x⟩⟩ :
      {s : Set (Trace n (d+1)) // s.Nonempty}).val =
      (⟨orbit T x,⟨x,orbit_self T x⟩⟩ : {s : Set (Trace n (d+1)) // s.Nonempty}).val from he))

theorem prefix_chart (h : through S T n) : chart S n d = chart T n d := by
  apply Equiv.ext
  intro x
  funext i
  change encode S x i = encode T x i
  simp only [encode,badge,prefix_rep h]

theorem prefix_words (h : through S T n) {a : Angle} {s : Pos}
    (B : Bank n a s) (past : List (Pos × Pos × Pos)) :
    words S B past = words T B past := by
  have he : useChart S B = useChart T B := by
    funext b j i
    simp only [useChart,prefix_chart h]
  have hp : physical S B = physical T B := by
    funext j z
    simp only [physical,stream,he]
  unfold words
  congr 1
  funext w z
  exact congrFun (congrFun hp _) _

def changeAt (T : Trees) (C : Config) (n : ℕ) (a : Angle) (s : Pos)
    (past : List (Pos × Pos × Pos)) : Words Bits n a s :=
  if h : s.val = Scale.rows n C.r then
    words T (Bank.mk (C.frame n a s h)) past
  else Rows.nextWords n a s past

theorem local_change (h : through S T (n+1)) : changeAt S (config S n) n =
    changeAt T (config T n) n := by
  rw [h.same]
  funext a s past
  unfold changeAt
  split
  · apply prefix_words h.before
  · rfl

def alternate (T : Trees) : Book Bits where
  initial := Plan.start
  rows := Plan.base
  words n := changeAt T (config T n) n

end ToralAbC.Nested.DualGauge
