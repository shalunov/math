import DDNativeDeepCopies
import DDNativeRowVariance

noncomputable section
open Function Equiv
namespace ToralAbC.Symbolic.Decoration
open ToralAbC.Nested.Descent.Shift.Paired.Native

theorem twist_window_index {n c l k : Nat} (a : Angle)
    (w : Fin (Twist.blocks n a.q*c) → List Letter) (hw : ∀ u, (w u).length = a.q)
    (m : Fin a.q) (d : Fin (Twist.blocks n a.q)) (z : Fin c) (r : Fin a.q)
    (hk : 2 ≤ k) (hk' : k+3 ≤ l) {t : Int} (ht : -(a.q:Int) ≤ t) (ht' : t ≤ a.q) :
    let ix := tick (Twist.blocks n a.q) c l a.q m.val d.val z.val k r.val
    let p : Int := (ix : Nat)+t
    0 ≤ p ∧ p < (twist n a c l w).length := by
  intro ix p
  let u := w (finProdFinEquiv (d,z))
  let A := twist n a c l w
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
  exact ⟨hp0,(Int.toNat_lt hp0).mp hp⟩

theorem cyclic_contiguous {U V : List Letter} (c : ContiguousCopy U V) {p : Int}
    (hp : 0 ≤ p) (hU : p < U.length) :
    cyclicRaw V ((c.beginAt:Nat)+p) = cyclicRaw U p := by
  unfold cyclicRaw
  rw [Int.emod_eq_of_lt hp hU]
  have hbb := c.bound
  have hb : ((c.beginAt:Nat):Int) + U.length ≤ V.length := by exact_mod_cast hbb
  have hm : (0:Int) ≤ c.beginAt := Int.natCast_nonneg _
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have he : (((c.beginAt:Nat):Int)+p).toNat = c.beginAt+p.toNat := by omega
  rw [he,c.readAt p.toNat ((Int.toNat_lt hp).mpr hU)]

#print axioms twist_window_index
#print axioms cyclic_contiguous
end ToralAbC.Symbolic.Decoration
