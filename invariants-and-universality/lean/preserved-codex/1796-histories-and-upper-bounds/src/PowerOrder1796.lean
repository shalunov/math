import PowerShift1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q T U n m : M.obj} {a x y : Radius M}

theorem nat_count_order (hn : M.mem n M.omega) (hm : M.mem m M.omega) (p : M.AtMost n m) :
    n = m ∨ M.mem n m := by
  rcases M.omega_ord.2.2 _ _ hn hm with l|l|l
  · exact .inl l
  · exact .inr l
  · exact ((M.finite_card hn).2 _ l (antisymm
      (sub_bound ((M.finite_card hn).1.1 _ l)) p)).elim

theorem nat_count_eq (hn : M.mem n M.omega) (hm : M.mem m M.omega) (p : M.Equinum n m) :
    n = m := by
  rcases nat_count_order hn hm (small_of_equinum p) with l|l
  · exact l
  · exact ((M.finite_card hm).2 _ l p).elim

theorem Tables.unit (e : Tables M Q T U) (hn : M.mem n M.omega)
    (v : raised M U (unitRadius M) n = frac y) :
    (unitRadius M).le y ∧ y.le (unitRadius M) := by
  have k := e.multiply (Times.one _) hn v v v
  exact ⟨(Times.one y).swap.le_of_mul k (radius_self _),
    k.le_of_mul (Times.one y).swap (radius_self _)⟩

theorem Tables.order (e : Tables M Q T U) (hn : M.mem n M.omega) (hm : M.mem m M.omega)
    (l : M.AtMost n m) (u : raised M U a n = frac x) (v : raised M U a m = frac y) :
    ((unitRadius M).le a → x.le y) ∧ (a.le (unitRadius M) → y.le x) := by
  obtain ⟨f,p⟩ := nat_offset_exists hn
  obtain ⟨i,hi,rfl⟩ := nat_offset_suffix_length p hn hm (nat_count_order hn hm l)
  obtain ⟨b,j⟩ := e.value a hi
  obtain ⟨c,z⟩ := e.value (unitRadius M) hi
  have k := e.shift p hi u j v
  have w := (Times.one x).swap
  have r := e.unit hi z
  exact ⟨fun h => w.monotone k (radius_self _) (le_radius r.1 (e.compare h hi z j)),
    fun h => k.monotone w (radius_self _) (le_radius (e.compare h hi j z) r.2)⟩

end IU1796.History
