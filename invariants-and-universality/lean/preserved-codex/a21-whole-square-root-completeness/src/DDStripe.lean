import DDTwoClocks
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical

variable (T : Trees) (e : Tolerances) {n : ℕ}

abbrev countCols (n : ℕ) := (DualGauge.actual T e n).c.val
abbrev Stripe (n : ℕ) := Fin (Twist.blocks n (widthAt T e n))
abbrev Site (n : ℕ) := Fin (countCols T e n)
abbrev PhaseIx (n : ℕ) := Fin (widthAt T e n)
abbrev State (n : ℕ) := PhaseIx T e n × Row T n

def rowAt (j : Row T (n+1)) (d : Stripe T e n) (z : Site T e n) :=
  fromSite T e n j (finProdFinEquiv (d,z))

theorem old_physical (j : Row T (n+1)) (d : Stripe T e n) (z : Site T e n) :
    rowAt T e j d z =
    finCongr (actual_size T e n) (DualGauge.physical T (DualGauge.actual T e n)
      (code T (n+1) j) (finProdFinEquiv (d,z))) := by
  rw [rowAt,fromSite,read_eq]
  rfl

theorem joint_flat (j : Row T (n+1)) (d : Stripe T e n) :
    Flat (fun z => (rowAt T e j d z,rowAt T e j (finRotate _ d) z)) := by
  simp only [old_physical]
  let u := finCongr (actual_size T e n)
  exact (DualGauge.adjacent T (DualGauge.actual T e n) (code T (n+1) j) d).rename
    (Equiv.prodCongr u u)

theorem single_flat (j : Row T (n+1)) (d : Stripe T e n) :
    Flat (rowAt T e j d) := first_flat _ (joint_flat T e j d)

def stateAt (j : Row T (n+1)) (m : PhaseIx T e n) (d : Stripe T e n)
    (r : PhaseIx T e n) (z : Site T e n) : State T e n :=
  (clock n (DualGauge.angleAt T e n) m d r,rowAt T e j d z)

theorem stripe_av (j : Row T (n+1)) (m : PhaseIx T e n) (d : Stripe T e n)
    (f : State T e n → ℝ) :
    av (fun r => av (fun z => f (stateAt T e j m d r z))) = av f := by
  let : Nonempty (Site T e n) := ⟨⟨0,(DualGauge.actual T e n).c.property⟩⟩
  let : Nonempty (Row T n) := ⟨zeroRows T n⟩
  rw [av_pair f]
  refine Eq.trans (av_congr fun r => av_flat (single_flat T e j d)
    (fun k => f (clock n (DualGauge.angleAt T e n) m d r,k))) ?_
  exact av_equiv (clockEquiv n (DualGauge.angleAt T e n) m d) (fun i => av fun k => f (i,k))

theorem joint_av (j : Row T (n+1)) (m : PhaseIx T e n) (h : Fin (2^n))
    (f g : State T e n → ℝ) :
    av (fun z : PhaseIx T e n × PhaseIx T e n =>
      let d := evenStripe n (DualGauge.angleAt T e n) h z.1
      av fun i => f (stateAt T e j m d z.2 i)*g (stateAt T e j m (finRotate _ d) z.2 i)) =
    av f * av g := by
  let : Nonempty (Site T e n) := ⟨⟨0,(DualGauge.actual T e n).c.property⟩⟩
  let : Nonempty (Row T n) := ⟨zeroRows T n⟩
  let P := PhaseIx T e n
  let R := Row T n
  let F := fun a : P × P => av (fun b : R × R => f (a.1,b.1) * g (a.2,b.2))
  refine Eq.trans (b:=av F) ?_ ?_
  · rw [← clocks_average n (DualGauge.angleAt T e n) m h F]
    apply av_congr
    intro z
    let d := evenStripe n (DualGauge.angleAt T e n) h z.1
    let w := twoClocks n (DualGauge.angleAt T e n) m h z
    exact av_flat (joint_flat T e j d) (fun b => f (w.1,b.1)*g (w.2,b.2))
  rw [← av_indep f g,← av_equiv (Equiv.prodProdProdComm P P R R),av_pair
    (fun i : (P × P) × (R × R) => f ((Equiv.prodProdProdComm P P R R) i).1 *
      g ((Equiv.prodProdProdComm P P R R) i).2)]
  rfl

end ToralAbC.Nested.Descent.Shift.Paired
