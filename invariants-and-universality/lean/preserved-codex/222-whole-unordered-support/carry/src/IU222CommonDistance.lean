import IU222SumTriangle
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y Z W : Real M → Real M}
  {d : N M} {f : Fn M}

theorem distance_triangle (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (z : SignalD M Z) (w : SignalD M W) (o b n : N M) (h : Chart d f) (r : Real M) :
    distanceSum P X Y Z o d b f n r ≤ twice
      (plus (distanceSum P X Y W o d b f n r) (distanceSum P X Z W o d b f n r)) := by
  apply sum_triangle (F:=rowGap P X Y Z o d b f) (G:=rowGap P X Y W o d b f)
    (H:=rowGap P X Z W o d b f) (fun j r => rowGapD p x y z o h (Num.const b) j r)
    (fun j r => rowGapD p x y w o h (Num.const b) j r)
    (fun j r => rowGapD p x z w o h (Num.const b) j r)
  intro j
  exact sum_triangle
    (F:=fun i => scoreGap P X Y Z o d b j (f i))
    (G:=fun i => scoreGap P X Y W o d b j (f i))
    (H:=fun i => scoreGap P X Z W o d b j (f i))
    (fun i r => scoreGapD p x y z o d (Num.const b) (Num.const j) ((FnV.fixed h.1).call i) r)
    (fun i r => scoreGapD p x y w o d (Num.const b) (Num.const j) ((FnV.fixed h.1).call i) r)
    (fun i r => scoreGapD p x z w o d (Num.const b) (Num.const j) ((FnV.fixed h.1).call i) r)
    r (fun i => squared_triangle (digitScore P X Y o d b j (f i) r)
      (digitScore P X Z o d b j (f i) r) (digitScore P X W o d b j (f i) r)) _

theorem through_common (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (z : SignalD M Z) (w : SignalD M W) (o : N M) (h : Chart d f) {r : Real M}
    (u : SquareChange P X Y W o d f r) (v : SquareChange P X Z W o d f r) :
    SquareChange P X Y Z o d f r := by
  intro g
  obtain ⟨a,t⟩ := u g
  obtain ⟨c,l⟩ := v g
  refine ⟨twice (plus a c),fun n => ?_⟩
  obtain ⟨m,i⟩ := t n
  obtain ⟨k,j⟩ := l n
  refine ⟨plus m k,fun b s => ?_⟩
  have e := sum_mono (i b (ll (leP _ _) s)) (j b (ll (leQ _ _) s))
  apply ll (distance_triangle p x y z w o b n h r)
  have z : weighted (twice (plus a c)) (square b) =
      twice (plus (weighted a (square b)) (weighted c (square b))) := by
    unfold twice
    rw [wt_comm _ (square b),wt_add,wt_add,wt_comm (square b) a,wt_comm (square b) c]
  rw [z]
  exact sum_mono e e

/-- The nominal next comparison on the original tagged observation.
Its data and energy terms have been constructed above. This definition
records a goal, without assuming that any model satisfies it. -/
def CommonDistance (P : Real M → Prop) (X Y Z : Real M → Real M) (o d : N M) (f : Fn M) :=
  AE M (fun r => SquareChange P X Y (Together Y Z) o d f r ∧
    SquareChange P X Z (Together Y Z) o d f r)

theorem common_distance_event (h : ChangeData P X Y Z) (o : N M) (g : Chart d f) :
    Region M (fun r => SquareChange P X Y (Together Y Z) o d f r ∧
      SquareChange P X Z (Together Y Z) o d f r) := by
  have w : SignalD M (Together Y Z) := fun r => (h.left r).join (h.right r)
  intro Γ A s r
  exact (squareChangeD h.domain h.input h.left w o g r).and
    (squareChangeD h.domain h.input h.right w o g r)

end IU222FO.Decode
