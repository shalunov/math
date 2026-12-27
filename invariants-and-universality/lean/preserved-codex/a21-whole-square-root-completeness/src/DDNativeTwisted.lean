import IUDecoration
import DDNativePlacement

namespace ToralAbC.Symbolic.Decoration
open ToralAbC.Nested.Descent.Shift.Paired.Native

theorem twist_window {n c l k : Nat} (a : Angle)
    (w : Fin (Twist.blocks n a.q*c) → List Letter)
    (hw : ∀ u, (w u).length = a.q)
    (m : Fin a.q) (d : Fin (Twist.blocks n a.q)) (z : Fin c) (r : Fin a.q)
    (hk : 2 ≤ k) (hk' : k+3 ≤ l) {t : Int} (ht : -(a.q:Int) ≤ t) (ht' : t ≤ a.q) :
    (twist n a c l w)[((tick (Twist.blocks n a.q) c l a.q m.val d.val z.val k r.val : Nat) + t : Int).toNat]? =
      (w (finProdFinEquiv (d,z)))[(((r.val:Int)+(residue n a m.val d.val:Int)+t)%a.q).toNat]? := by
  exact parentRaw_window beginMark endMark (fun m d => residue n a m.val d.val)
    (fun d z => w (finProdFinEquiv (d,z))) (fun d z => hw (finProdFinEquiv (d,z)))
    (fun m d => Nat.mod_lt _ a.pos) m d z hk hk' r.isLt ht ht'

#print axioms twist_window
end ToralAbC.Symbolic.Decoration
