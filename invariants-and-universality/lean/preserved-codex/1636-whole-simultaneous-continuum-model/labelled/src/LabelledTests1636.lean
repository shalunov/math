import LabelledAligned1636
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
namespace Labelled
open Quadratic
open Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}
variable {δ : V.obj → V.obj → V.obj} {β' : V.obj → V.obj}
variable {C' : Layout P X Y}
variable {R' : Free P}
variable {lie : Bool} {G': Space s}

theorem diagDP (R' : Free P) (Q : Space s) (U : V.obj) {a : 𝒳 → V.obj} (h : DF 𝒞 a) :
    DP 𝒞 (fun z => R'.Diagonal Q U (a z)) := by
  unfold Free.Diagonal Free.wt
  apply DP.every
  apply DP.imp (DP.mem (DF.here _) (DF.const _ _))
  apply DP.every
  exact (DP.mem (DF.here _) (DF.const _ _)).imp
    (DP.eq (Q.ds (DF.here1.ev (R'.slotDF (DF.here _) (DF.here _))) h.up.up) (DF.const _ _))

theorem pairDP (R' : Free P) (Q : Space s) (U : V.obj) : Internal2 V (R'.Pairs Q U) := by
  intro _ _ _ _ x y
  unfold Free.Pairs Free.wt
  apply DP.every
  apply DP.imp (DP.mem (DF.here _) (DF.const _ _))
  apply DP.every; apply DP.every
  apply DP.imp (DP.mem DF.here1 (DF.const _ _))
  apply DP.imp (DP.mem (DF.here _) (DF.const _ _))
  exact DP.eq (Q.dp
    (Q.ds (DF.here1.up.ev (R'.slotDF DF.here1 (DF.here _))) x.up.up.up)
    (Q.ds (DF.here1.up.ev (R'.slotDF (DF.here _) DF.here1)) y.up.up.up)) (DF.const _ _)

def Allows (R' : Free P) (Q : Space s) (U r : V.obj) (lie : Bool) (i j x y : V.obj) :=
  V.mem x Q.X ∧ V.ev r x = Q.O ∧ R'.Pairs Q U x y ∧
  (i = j → R'.Diagonal Q U x) ∧
  (lie = true → (Q.plus x y = Q.O ∧ (i = j → x = Q.O)))

theorem allowsDP (R' : Free P) (Q : Space s) (U r : V.obj) (lie : Bool) :
    quad V (Allows R' Q U r lie) := by
  intro _ _ _ _ _ _ i j x y
  unfold Allows
  refine (DP.mem x (DF.const _ _)).both ((DP.eq ((DF.const _ _).ev x) (DF.const _ _)).both
    ((pairDP R' Q U x y).both (((DP.eq i j).imp (diagDP R' Q U x)).both ?_)))
  cases lie
  · exact (DP.eq x x).congr fun _ => ⟨fun _ h => Bool.noConfusion h,fun _ => rfl⟩
  exact ((DP.eq (Q.dp x y) (DF.const _ _)).both ((DP.eq i j).imp (DP.eq x (DF.const _ _)))).congr
    fun _ => ⟨fun h _ => h,fun h => h rfl⟩

def guarded (R' : Free P) (Q : Space s) (U r : V.obj) (lie : Bool)
    (γ : V.obj → V.obj → V.obj) (i j : V.obj) :=
  if Allows R' Q U r lie i j (γ i j) (γ j i) ∧ Allows R' Q U r lie j i (γ j i) (γ i j)
  then γ i j else Q.O

theorem guardedDF (R' : Free P) (Q : Space s) (U r : V.obj) (lie : Bool)
    (d : Binary V γ) : Binary V (guarded R' Q U r lie γ) := by
  intro _ _ _ _ i j
  have h : quad V (Allows R' Q U r lie) := allowsDP R' Q U r lie
  exact branch ((h i.up j.up (d i.up j.up) (d j.up i.up)).both
    (h j.up i.up (d j.up i.up) (d i.up j.up))) (d i j) (DF.const _ _)

end Labelled
end Interval
end IU1636.Relative
