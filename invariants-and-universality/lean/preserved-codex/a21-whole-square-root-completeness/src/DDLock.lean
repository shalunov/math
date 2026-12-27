import DDComplete
import DGHierarchy

/-! The action at one stage is forced at the next finer comparison.
Copy positions may be entirely unrelated within the two reflected cells. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Descent.Dual
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open DualGauge
variable (T : Trees) (e : Tolerances) {n t : ℕ}

theorem low_cell (ht : t+1 ≤ Variable.rank T n) (j : Row T (n+1))
    (c : (DualGauge.actual T e n).Cell) (x y : (DualGauge.actual T e n).Time) :
    lowAt T e ht j (finProdFinEquiv (c,x)) = lowAt T e ht j (finProdFinEquiv (c,y)) := by
  let B := DualGauge.actual T e n
  let r : B.Ix := ⟨t,ht.trans (Nat.le_succ _)⟩
  let u := tagged T B (code T (n+1) j) c
  have he : (split (prior n) (B.F.oldCode (B.atom u c x) r)).1 =
      (split (prior n) (B.F.oldCode (B.atom u c y) r)).1 := by rw [B.field,B.field]
  funext i
  have hh := congrFun he i
  rw [split_low,split_low] at hh
  simp only [lowAt,read_eq]
  erw [DualGauge.at_cell,DualGauge.at_cell]
  exact hh

theorem low_change (ht : t+1 ≤ Variable.rank T n)
    (j k : Row T (n+1)) (x y : Sites T e n)
    {g : Branch.Vector} (hg : present T n t g)
    (he : π T ht (older T e n k y) = move T ht g (π T ht (older T e n j x))) (i : Fin n) :
    lowAt T e ht k y i = lowAt T e ht j x i + g (label T i.val) := by
  have hh := congrArg (expose T ht) he
  rw [expose_row,move_view,expose_row,older_code,older_code] at hh
  have hv := congrFun (congrFun hh (Fin.last t)) (i.castLE (room n).le)
  change _ = _ + sample T n (rho t g) (i.castLE (room n).le) at hv
  rw [rho_same hg,sample,ite_eq_left (show (i.castLE (room n).le).val < n from i.isLt)] at hv
  simp only [lowAt,read_eq]
  exact hv

theorem forced_same (ht : t+1 ≤ Variable.rank T n)
    {j k : Row T (n+1)} {g f : Branch.Vector} (hg : present T n t g) (hf : present T n t f)
    (hp : parity g = 1) (he : responds T ht j k g)
    (c : (DualGauge.actual T e n).Cell) (x y : (DualGauge.actual T e n).Time)
    (hc : π T ht (older T e n k (finProdFinEquiv (c.rev,y))) =
      move T ht f (π T ht (older T e n j (finProdFinEquiv (c,x))))) : g = f := by
  suffices (⟨g,hg⟩ : {g // present T n t g}) = ⟨f,hf⟩ from congrArg Subtype.val this
  apply group_inj T n t
  funext i
  have ha := low_change T e ht j k _ _ hf hc i
  rw [low_reading T e ht j k hg hp he,rev_pair,Fin.rev_rev,low_cell T e ht j c y.rev x] at ha
  exact add_left_cancel ha

end ToralAbC.Nested.Descent.Dual
