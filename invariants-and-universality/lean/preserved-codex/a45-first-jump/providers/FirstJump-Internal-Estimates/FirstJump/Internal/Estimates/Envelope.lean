import FirstJump.Internal.Estimates.Selected

/-! A common nonnegative table for the signed drift. This sum is over
the finite state index, after taking the signed conditional sum inside
each state. Summing in the opposite order recovers the exact Coding.drift. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open RR.Internal.Rounding
open FirstJump.Coding.Internal
variable {H : N M → Real M → N M → Fn M}
open IU8114
variable {d n q : N M}

def states (H : N M → Real M → N M → Fn M) (d : N M) :=
  pow (spanBits d (pastRows H d))

def errors (H : N M → Real M → N M → Fn M) (d n q s i : N M) :=
  let w := pastRows H d
  let y := parentAt d w s
  let Z := children y d (Coding.Internal.bitAt d w s) (markers H d)
  let m := pow (width (plan H) d)
  distance (Coding.Internal.rows H Z n q m i) (Coding.Internal.rows H (fun _ => y) n q m i)

def envelope (H : N M → Real M → N M → Fn M) (d n q i : N M) :=
  accum (fun s => errors H d n q s i) (states H d)

theorem errorsD (h : GridDef H) (d n q : N M) : Matrix (errors H d n q) := by
  intro Γ A I J s i
  let w := Num.const (A:=A) (pastRows H d)
  let y := parentD (Num.const d) w s
  let z := kidsD y (Num.const d) (bitAtD (Num.const d) w s) (Num.const (markers H d))
  let t := Num.const (A:=A) (pow (width (plan H) d))
  exact absD ((Coding.Internal.rowsD h z (Num.const n) (Num.const q) t).call i)
    ((Coding.Internal.rowsD h (sameD y) (Num.const n) (Num.const q) t).call i)

theorem envelope_in (h : GridDef H) (d n q : N M) : Inside (envelope H d n q) :=
  Matrix.total (f:=fun i s => errors H d n q s i) (Matrix.flip (errorsD h d n q)) _

theorem envelope_mass (h : GridDef H) (d n q : N M) :
    accum (envelope H d n q) (pow q) = drift H d n q := by
  refine (interchange (errorsD h d n q) (states H d) (pow q)).symm.trans ?_
  unfold errors
  rw [width_plan H d]
  rfl

theorem envelope_bound (h : Majorant H) (d n : N M) :
    Later fun q => stretch (accum (envelope H d n q) (pow q)) d ≤
      stretch (mass q) (width (plan H) d) := by
  apply (drift_bound h d n).map
  intro q p
  rw [envelope_mass h.internal]
  exact p

theorem envelope_point (h : GridDef H) (d n q i : N M) (x r t : Real M) :
    distance (positive H d n q x r t i) (negative H d n q x r t i) ≤ envelope H d n q i := by
  have p := index_spec h d x (join r t)
  have f : Inside (fun s => errors H d n q s i) :=
    Matrix.row (f:=fun i s => errors H d n q s i) (Matrix.flip (errorsD h d n q)) i
  have w := one_term f p.1
  rw [positive_eq h]
  unfold errors at w
  simp only [p.2.1,p.2.2] at w
  exact w

def startRow (H : N M → Real M → N M → Fn M) (d n q : N M) :=
  Coding.Internal.rows H (parentAt d (pastRows H d)) n q (states H d)

theorem start_in (h : GridDef H) (d n q : N M) : Inside (startRow H d n q) :=
  rows_in h (fun i => parentD (Num.const _) (Num.const _) i) _ _ _

theorem start_bound (h : Majorant H) (d n : N M) :
    Later fun q => stretch (accum (startRow H d n q) (pow q)) n ≤
      times (mass q) (states H d) :=
  mean_rows h (fun i => parentD (Num.const _) (Num.const _) i) _ _

theorem start_point (h : GridDef H) (d n q i : N M) (x r t : Real M) :
    column H d n q i x r t ≤ startRow H d n q i := by
  have p := index_spec h d x (join r t)
  have z : SeqD (parentAt d (pastRows H d)) := fun j => parentD (Num.const _) (Num.const _) j
  have w := one_term (byIndex h z n q i) p.1
  rw [p.2.1] at w
  exact w

end FirstJump.Internal.Estimates
