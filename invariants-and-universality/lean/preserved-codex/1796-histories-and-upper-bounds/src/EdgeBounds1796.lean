import GridProduct1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q T U : M.obj} {a b c r s t h i u v : Radius M}

def EdgeControl (a t : Radius M) :=
  (unitRadius M).le t ∧ a.le t ∧ (reciprocal a).le t

theorem control_factor (a : Radius M) : ∃ t, EdgeControl a t := by
  have l : ∃ u, (unitRadius M).le u ∧ a.le u := by
    rcases radius_le_total (unitRadius M) a with g|g
    · exact ⟨a,g,radius_self _⟩
    · exact ⟨_,radius_self _,g⟩
  obtain ⟨u,k,z⟩ := l
  rcases radius_le_total u (reciprocal a) with g|g
  · exact ⟨_,le_radius k g,le_radius z g,radius_self _⟩
  · exact ⟨u,k,z,g⟩

theorem reverse_step (h : Times a b c) (p : Times (reciprocal a) c r) :
    b.le r := h.divide p (radius_self _)

theorem EdgePick.control (m : Tables M Q T U) (cl : EdgeControl a t)
    (l : i.num = M.succ h.num) (k : EdgePick M U a h i b)
    (q : EdgePick M U a h i c) (z : Times t c r) : b.le r := by
  have same (w : b = c) : b.le r := w ▸
    (Times.one c).monotone z cl.1 (radius_self _)
  rcases k with x|x <;> rcases q with y|y
  · exact same (same_radius (x.symm.trans y))
  · rw [l] at y
    obtain ⟨v,j⟩ := times_exists (reciprocal a) c
    exact le_radius (reverse_step (m.pow.step m.base h.numNat x y) j)
      (j.monotone z cl.2.2 (radius_self _))
  · rw [l] at x
    exact (m.pow.step m.base h.numNat y x).monotone z cl.2.1 (radius_self _)
  exact same (same_radius (x.symm.trans y))

theorem edge_pair (m : Tables M Q T U) (l : i.num = M.succ h.num)
    (k : Times a b c) (v1 : EdgeControl a r) (v2 : EdgeControl b s)
    (w : Times r s t) {x y z j : Radius M}
    (p : EdgePick M U a h i x) (q : EdgePick M U b h i y) (o : EdgePick M U c h i z)
    (g : Times x y j) {e} (d : Times t z e) : j.le e := by
  have row : ∃ α β, EdgePick M U a h i α ∧ EdgePick M U b h i β ∧ Times α β z := by
    rcases o with o|o
    · obtain ⟨α,f⟩ := m.value a h.numNat
      obtain ⟨β,g'⟩ := m.value b h.numNat
      exact ⟨α,β,.inl f,.inl g',m.multiply k h.numNat f g' o⟩
    obtain ⟨α,f⟩ := m.value a i.numNat
    obtain ⟨β,g'⟩ := m.value b i.numNat
    exact ⟨α,β,.inr f,.inr g',m.multiply k i.numNat f g' o⟩
  obtain ⟨α,β,ch,dh,mul⟩ := row
  obtain ⟨A,s1⟩ := times_exists r α
  obtain ⟨B,s2⟩ := times_exists s β
  exact g.monotone (Times.mix w mul s1 s2 d)
    (p.control m v1 l ch s1) (q.control m v2 l dh s2)

end IU1796.History
