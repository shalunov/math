import DDNativeTwisted
import DDNativeMass

namespace ToralAbC.Symbolic.Decoration
open ToralAbC.Nested.Descent.Shift.Paired.Native

theorem sheltered_pair {n c l k : Nat} (a : Angle)
    (w : Fin (Twist.blocks n a.q*c) → List Letter)
    (hw : ∀ u, (w u).length = a.q)
    (m : Fin a.q) (d d' : Fin (Twist.blocks n a.q)) (hd : d'.val = d.val+1)
    (z : Fin c) (r : Fin a.q) (hk : 2 ≤ k) (hk' : k+3 ≤ l)
    {t : Int} (ht : -(a.q:Int) ≤ t) (ht' : t ≤ a.q) :
    let u := tick (Twist.blocks n a.q) c l a.q m.val d.val z.val k r.val
    let step := c*l*a.q
    (twist n a c l w)[((u:Nat) + t : Int).toNat]? =
      (w (finProdFinEquiv (d,z)))[(((r.val:Int)+(residue n a m.val d.val:Int)+t)%a.q).toNat]? ∧
    (twist n a c l w)[((u+step:Nat) + t : Int).toNat]? =
      (w (finProdFinEquiv (d',z)))[(((r.val:Int)+(residue n a m.val d'.val:Int)+t)%a.q).toNat]? := by
  intro u step
  constructor
  · exact twist_window a w hw m d z r hk hk' ht ht'
  · have he : tick (Twist.blocks n a.q) c l a.q m.val d'.val z.val k r.val = u+step := by
      rw [hd,tick_succ_stripe]
    rw [←he]
    exact twist_window a w hw m d' z r hk hk' ht ht'

theorem count_protected_actual (n c q l : Nat) (hl : 8 ≤ l) :
    q * Twist.blocks n q * c * l * q ≤ 8 * (q * (2^n*q) * c * (l-4) * q) := by
  rw [Twist.blocks_eq,Twist.M]
  exact one_eighth_actual (2^n) c q l hl

theorem selected_next (n : Nat) (a : Angle) (h : Fin (2^n)) (i : Fin a.q) :
    2 * (h.val * a.q + i.val) + 1 < Twist.blocks n a.q := by
  rw [Twist.blocks_eq,Twist.M]
  have h := even_successor_bound h.isLt i.isLt
  omega

#print axioms sheltered_pair
#print axioms count_protected_actual
#print axioms selected_next
end ToralAbC.Symbolic.Decoration
