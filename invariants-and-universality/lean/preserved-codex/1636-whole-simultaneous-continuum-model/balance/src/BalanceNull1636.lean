import BalanceTotal1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Balance
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
open IU16410.Construct (successor_ord)
variable {G : GroupCode V} {α β γ : V.obj → Point G} {p' q' : Point G}

abbrev Seq (G : GroupCode V) := V.obj → Quad G
abbrev action (s : Letters G) (x y : Seq G) : Seq G := fun i => Quad.act s.toCubic (x i) (y i)
abbrev totals (x : Seq G) := fun i => (x i).total

def Null (s : Letters G) (x : Seq G) :=
  (∀ i, V.mem i V.omegaTwo → Quad.Fit s (x i)) ∧ Sum s.Layer (totals x) 1

namespace Null
variable {s : Letters G} {x y : Seq G}

theorem inside (p : Null s x) : s.plane.In (totals x) :=
  fun _ h => (p.1 _ h).combined

theorem unit (s : Letters G) : Null s 1 := by
  refine ⟨fun _ _ => Quad.Fit.unit s,(quiet (s.central s.z_unit)).congr ?_⟩
  intro _ _
  change 1 = (1 : Point G)*1⁻¹*(1*1⁻¹)
  simp

theorem congr (p : Null s x) (e : ∀ i, V.mem i V.omegaTwo → x i = y i) : Null s y :=
  ⟨fun i h => e _ h ▸ p.1 i h,p.2.congr (fun _ h => congrArg Quad.total (e _ h))⟩

theorem mul (p : Null s x) (q : Null s y) : Null s (x*y) := by
  have r := s.plane.sums p.inside p.2 q.2
  rw [one_mul] at r
  exact ⟨fun _ h => (p.1 _ h).mul (q.1 _ h),r.congr (fun _ h => ((p.1 _ h).total_mul (q.1 _ h)).symm)⟩

theorem inv (p : Null s x) : Null s x⁻¹ := by
  have r := s.plane.negative p.inside p.2
  rw [inv_one] at r
  exact ⟨fun _ h => (p.1 _ h).inv,r.congr (fun _ h => (p.1 _ h).total_inv.symm)⟩

theorem with_zero (p : Null s x)
    (e : ∀ i, V.mem i V.omegaTwo → (action s x y i).total = 1) : Null s (action s x y) :=
  ⟨fun _ h => (p.1 _ h).trigger _,(quiet (s.central s.z_unit)).congr (fun _ h => (e _ h).symm)⟩

theorem with_letter (p : Null s x) (m : Point G)
    (e : ∀ i, V.mem i V.omegaTwo → ∃ n, y i = Quad.placed m n) : Null s (action s x y) := by
  refine ⟨fun _ h => (p.1 _ h).trigger _,(s.contract p.inside p.2 m).congr ?_⟩
  intro i h
  obtain ⟨n,a⟩ := e i h
  unfold totals action
  rw [a,(p.1 _ h).for_placed]

theorem with_control (p : Null s x)
    (e : ∀ i, V.mem i V.omegaTwo → y i = Quad.control s ∨ y i = 1) : Null s (action s x y) := by
  apply p.with_zero
  intro i h
  unfold action
  rcases e i h with l|l
  · rw [l,(p.1 _ h).for_control]
  rw [l,(p.1 _ h).for_unit]

theorem with_marked (p : Null s x)
    (e : ∀ i, V.mem i V.omegaTwo → ∃ m, s.Layer m ∧ y i = Quad.marked m) : Null s (action s x y) := by
  apply p.with_zero
  intro i h
  obtain ⟨m,k,l⟩ := e i h
  unfold action
  rw [l,(p.1 _ h).for_marked k]
end Null

end Balance
end Interval
end IU1636.Relative
