import GridOpens1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

open IU16411.Top
variable (H P : GroupCode M) {t T B S z : M.obj}

def PowerCode (M : ZFCModel.{0}) (k z y : M.obj) :=
  ∃ A m e i t X n u j T, Components M z A m e i t ∧ Components M y X n u j T ∧
    PowerData M k A m e i X n u j ∧ InitialOpens M k t X T

theorem dPowerCode (M : ZFCModel.{0}) (k z y : Nat) :
    M.D (fun s => PowerCode M (s k) (s z) (s y)) := by
  unfold PowerCode Components
  repeat first | apply dPowerData | apply dInitial | apply D.orderedEq | apply D.both | apply D.some

theorem grid_code (g : Grid H P t T B S) :
    PowerCode M M.K (diagram H t) z ↔ z = diagram P T := by
  constructor
  · rintro ⟨A,m,e,i,r,X,n,u,j,D,h,l,f,w⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := tuple_inj (components_iff.mp h)
    obtain ⟨v,b,c,d⟩ := grid_unique H P g.point f
    rw [v] at w
    have eq := M.laws.ext D T (fun x => (w x).trans ((grid_opens H P g) x).symm)
    rw [v,b,c,d,eq] at l
    exact components_iff.mp l
  rintro rfl
  exact ⟨_,_,_,_,_,_,_,_,_,_,components_iff.mpr rfl,components_iff.mpr rfl,
    grid_algebra H P g.point,grid_opens H P g⟩

def AllAbelian (M : ZFCModel.{0}) (H : GroupCode M) (t : M.obj) :=
  HausdorffGroup H t ∧ Abelian H ∧ WeightLE H t M.K

theorem grid_at (cp : M.CountablePower M.K) (h : MetricClass M Abelian H t) :
    ∃ P : GroupCode M, ∃ T B S, Grid H P t T B S ∧ AllAbelian M P T := by
  obtain ⟨J,p⟩ := Top.pointwise H
  obtain ⟨_,a⟩ := metrize H h.1
  obtain ⟨T,B,S,g⟩ := grid_count p (metric_sin H a h.2.2) h.2.1 cp
  exact ⟨J,T,B,S,g,⟨g.group,g.sin.hausdorff⟩,grid_abelian H J p h.2.2,grid_upper H J g⟩

end IU1796.History
