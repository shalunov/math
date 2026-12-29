import RR.ModelCoins
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery

variable {G : Real M → Prop} {g : Real M → Real M}
variable {B C : Bi M} (D : Moves M) (c : Coins D.m) (q : Op M)

def sons (B : Bi M) (x y : Real M) (i : N M) :=
  applyAt q i (B (D.T i x) (lane (S i) y))

def update (B : Bi M) (x y : Real M) :=
  threshold (eight D.m) (five D.m) (c.draw y) (sons D q B x y)

def pinned (G : Real M → Prop) (g : Real M → Real M) (B : Bi M) (x y : Real M) :=
  if G x then visible g x else update D c q B x y

theorem updateD : TransformD (update D c q) := by
  intro Γ A R X Y u v z
  let i := Num.norm (V.last A)
  exact thresholdD (B:=fun t => sons D q (fromCode M (R t)) (X t) (Y t))
    (Num.const _) (Num.const _) (c.drawD z)
    (applyD q i (codeD u.up (D.stepD i v.up) (laneD i.s z.up)))

theorem pinnedD (a : Region M G) (v : Field (fun x => (g x).v)) :
    TransformD (pinned D c q G g) :=
  fun u x y => chooseD (a x) (Reading.visible_map v x) (updateD D c q u x y)

theorem sonsD (d : BiD B) (x y : Real M) : RowsD (sons D q B x y) :=
  fun i => applyD q i (d (D.stepD i (RV.const _)) (laneD i.s (RV.const _)))

theorem update_mon : Mon (update D c q) := by
  intro B C d e h x y k
  have u : RowsD (sons D q B x y) := sonsD D q d x y
  have v : RowsD (sons D q C x y) := sonsD D q e x y
  rw [update,update,threshold_spec u,threshold_spec v]
  intro r
  apply tll r
  apply tally_mono (fun i => (bitD (u i) (Num.const _)).eq (Num.const _))
    (fun i => (bitD (v i) (Num.const _)).eq (Num.const _))
  intro i _
  rw [sons,sons,apply_bit,apply_bit]
  exact mono q (h _ _)

theorem pinned_mon : Mon (pinned D c q G g) := by
  intro B C d e h x y k
  rw [pinned,pinned]
  by_cases p : G x
  · rw [ite_eq_left p,ite_eq_left p]
    exact id
  rw [ite_eq_right p,ite_eq_right p]
  exact update_mon D c q _ _ d e h x y k

def result (G : Real M → Prop) (g : Real M → Real M) := least (pinned D c q G g)

theorem resultD (a : Region M G) (v : Field (fun x => (g x).v)) :
    BiD (result D c q G g) := leastD (pinnedD D c q a v)

theorem result_pinned (a : Region M G) (v : Field (fun x => (g x).v))
    (x y : Real M) :
    result D c q G g x y = pinned D c q G g (result D c q G g) x y :=
  congrFun (congrFun (least_fixed (pinnedD D c q a v) (pinned_mon D c q)) x) y

theorem result_good (a : Region M G) (v : Field (fun x => (g x).v)) (h : G x)
    (y : Real M) : result D c q G g x y = visible g x := by
  rw [result_pinned D c q a v,pinned,ite_eq_left h]

theorem fixed (a : Region M G) (v : Field (fun x => (g x).v))
    (e : ExactNode G g D.T D.m q) :
    result D c q G g = update D c q (result D c q G g) := by
  funext x y
  by_cases h : G x
  · rw [result_good D c q a v h]
    symm
    apply e x h (fun i => result D c q G g (D.T i x) (lane (S i) y)) _ _ _ (c.get y).1
    · exact fun i => resultD D c q a v (D.stepD i (RV.const x)) (laneD i.s (RV.const y))
    exact fun _ _ b => result_good D c q a v b _
  exact (result_pinned D c q a v x y).trans (ite_eq_right h)

end Lottery

end Listing
end RR.Internal
