import DDNativeSelection

namespace ToralAbC.Symbolic.Decoration
open ToralAbC.Nested.Descent.Shift.Paired.Native

def cyclicRaw (w : List Letter) (i : Int) : Letter :=
  (w[(i % (w.length:Int)).toNat]?).getD beginMark

theorem true_cyclic_window {n c l k : Nat} (a : Angle)
    (w : Fin (Twist.blocks n a.q*c) → List Letter)
    (hw : ∀ u, (w u).length = a.q)
    (m : Fin a.q) (d : Fin (Twist.blocks n a.q)) (z : Fin c) (r : Fin a.q)
    (hk : 2 ≤ k) (hk' : k+3 ≤ l) {t : Int} (ht : -(a.q:Int) ≤ t) (ht' : t ≤ a.q) :
    let ix := tick (Twist.blocks n a.q) c l a.q m.val d.val z.val k r.val
    let phase := (r.val + residue n a m.val d.val) % a.q
    cyclicRaw (twist n a c l w) ((ix:Nat)+t) =
      cyclicRaw (w (finProdFinEquiv (d,z))) ((phase:Nat)+t) := by
  intro ix phase
  let u := w (finProdFinEquiv (d,z))
  let A := twist n a c l w
  let p : Int := (ix : Nat)+t
  let j : Nat := (((r.val:Int)+(residue n a m.val d.val:Int)+t)%a.q).toNat
  have h1 : A[p.toNat]? = u[j]? := twist_window a w hw m d z r hk hk' ht ht'
  have hu : u.length = a.q := hw _
  have hq : (0:Int) < a.q := by exact_mod_cast a.pos
  have hj : j < u.length := by
    rw [hu]
    exact (Int.toNat_lt (Int.emod_nonneg _ (ne_of_gt hq))).mpr (Int.emod_lt_of_pos _ hq)
  have hp : p.toNat < A.length := by
    by_contra! hn
    rw [List.getElem?_eq_none_iff.mpr hn,List.getElem?_eq_getElem hj] at h1
    cases h1
  have hlow : a.q ≤ ix := by
    dsimp [ix,tick]
    apply le_trans _ (Nat.le_add_right _ _)
    simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right a.q (by omega : 1 ≤ ((m.val * Twist.blocks n a.q + d.val) * c + z.val) * l + k)
  have hlow' : (a.q:Int) ≤ ix := by exact_mod_cast hlow
  have hp0 : 0 ≤ p := by dsimp [p]; omega
  have hp' : p < A.length := (Int.toNat_lt hp0).mp hp
  have hmod : p % (A.length : Int) = p := Int.emod_eq_of_lt hp0 hp'
  have hj' : ((((phase:Nat):Int)+t) % (u.length:Int)).toNat = j := by
    dsimp [phase,j]
    simp only [hu,Int.emod_add_emod]
  change A[(p % (A.length:Int)).toNat]?.getD beginMark =
    u[((((phase:Nat):Int)+t) % (u.length:Int)).toNat]?.getD beginMark
  rw [hmod,hj',h1]

theorem true_cyclic_pair {n c l k : Nat} (a : Angle)
    (w : Fin (Twist.blocks n a.q*c) → List Letter)
    (hw : ∀ u, (w u).length = a.q)
    (m : Fin a.q) (d d' : Fin (Twist.blocks n a.q)) (hd : d'.val = d.val+1)
    (z : Fin c) (r : Fin a.q) (hk : 2 ≤ k) (hk' : k+3 ≤ l)
    {t : Int} (ht : -(a.q:Int) ≤ t) (ht' : t ≤ a.q) :
    let old := w (finProdFinEquiv (d,z))
    let next := w (finProdFinEquiv (d',z))
    let u := tick (Twist.blocks n a.q) c l a.q m.val d.val z.val k r.val
    let step := c*l*a.q
    let phase := (r.val + residue n a m.val d.val) % a.q
    let phase' := (r.val + residue n a m.val d'.val) % a.q
    cyclicRaw (twist n a c l w) ((u:Nat)+t) = cyclicRaw old ((phase:Nat)+t) ∧
    cyclicRaw (twist n a c l w) ((u+step:Nat)+t) = cyclicRaw next ((phase':Nat)+t) := by
  intro old next u step phase phase'
  constructor
  · exact true_cyclic_window a w hw m d z r hk hk' ht ht'
  · have he : tick (Twist.blocks n a.q) c l a.q m.val d'.val z.val k r.val = u+step := by
      rw [hd,tick_succ_stripe]
    rw [←he]
    exact true_cyclic_window a w hw m d' z r hk hk' ht ht'

#print axioms true_cyclic_pair
#print axioms true_cyclic_window
end ToralAbC.Symbolic.Decoration
