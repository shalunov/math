import IU4101SyncCommonSchedule
import IU4101ActualPair
import IU4101GroundTruth
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4101Sync
open IU16410 IU823FO IU4101Fusion IU4101ActualRelative IU222FO.ActualRelative
open IU4101Chart IU4101CodedForce IU4101CodedForce.Ground IU4101InternalCollapse IU4103
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M : Model.{u}} {p : Real M} {b c T A₀ L O g : M.obj}
variable {s : Setting M} {π : PresentationIn s p b c T A₀ L O}
variable {W Slots A d P G Q J B B' U U' R At N Z R' At' N' Z' H S S' e
  D E X Y r F V' r' F' V'' V₀ K p₀ q₀ z₀ f ranks : (inner p).obj}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

/-- Compare through any given starting rectangle. The output test uses
    the original chart and both traces of the actual paired realization. -/
theorem actual_common {α : WiringData (inner p)}
    {Banks Left Right : (inner p).obj} (chart : FixedTarget s c T)
    (lay : IU4101Rich.Layout α π.H.a W) (lad : α.L = π.H.L)
    (sc : IU4102.succ π.c₀ π.b₀) (rk : Ranks α π.H.a π.X ranks)
    (inside : ReductionIn s π (g := g) f ranks)
    (idx : Index π.b₀ e)
    (sys : System (inner p).omega π.b₀ π.H.L B Slots A d U P G)
    (sys' : System (inner p).omega π.b₀ π.H.L B' Slots A d U' Q J)
    (cut : CutBank π.c₀ π.b₀ H S B) (cut' : CutBank π.c₀ π.b₀ H S' B')
    (v : Readout (inner p).omega π.H.a π.b₀ π.H.L W B Slots P G
      π.X π.B π.edges π.labels R At N Z)
    (v' : Readout (inner p).omega π.H.a π.b₀ π.H.L W B' Slots Q J
      π.X π.B π.edges π.labels R' At' N' Z')
    (tree : Tree (inner p).omega π.H.a π.H.L (addresses (inner p)) (inner p).omega Banks)
    (l : Side (inner p).omega π.H.a π.H.L (addresses (inner p)) (inner p).omega Banks
      P G (observations P π.outputs Z) Left)
    (m : Side (inner p).omega π.H.a π.H.L (addresses (inner p)) (inner p).omega Banks
      Q J (observations Q π.outputs Z') Right)
    (sq : Square P Q G J V₀ K) (pp : p₀ ∈ P) (qq : q₀ ∈ Q) :
    ∃ X Y r F V' D r' F' V'' E,
      DirectedFilter P G X ∧ p₀ ∈ X ∧ DirectedFilter Q J Y ∧ q₀ ∈ Y ∧
      Run (inner p).omega π.H.a π.b₀ π.H.L W B Slots A U X r F V' D ∧
      Run (inner p).omega π.H.a π.b₀ π.H.L W B' Slots A U' Y r' F' V'' E ∧
      (HitCommon Left Right X Y π.c₀ (origin (inner p)).v (origin (inner p)).v ↔
        SameSamples F F' π.c₀) ∧
      (S = S' → HitCommon Left Right X Y π.c₀ (origin (inner p)).v (origin (inner p)).v) := by
  obtain ⟨a,ag,ai⟩ := π.H.count
  have ix : Index π.H.a a := ⟨ag,ai⟩
  obtain ⟨_,sched,finish⟩ := common_schedule (inner_zf p) ix tree l m sq
  obtain ⟨X,Y,r,F,V',D,r',F',V'',E,z,t,t',y,y',xf,px,yf,qy,pr,hit,run,run',ev,read,
    ev',read',dy,ey,eq,both⟩ := actual_pair lay lad sc rk inside idx sys sys' cut cut'
      v v' sq pp qq sched
  have rules := finish z X Y pr xf yf hit
  have left : Trace s π P G X Z D := ⟨xf,t,ev,read⟩
  have right : Trace s π Q J Y Z' E := ⟨yf,t',ev',read'⟩
  have compare := realized_output_iff s π chart inside left right rules dy ey
  exact ⟨X,Y,r,F,V',D,r',F',V'',E,xf,px,yf,qy,run,run',compare.symm.trans eq,
    fun e => compare.mp (both e)⟩

end IU4101Sync
