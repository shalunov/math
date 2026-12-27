import PowerSurjective1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q T U : M.obj} {a b c d t r w : Radius M}

theorem unit_numer (l : (unitRadius M).le b) : M.AtMost b.den b.num := by
  obtain ⟨A,k⟩ := M.cartesian M.one b.den
  obtain ⟨B,j⟩ := M.cartesian b.num M.one
  obtain ⟨C,g⟩ := M.cartesian M.one b.num
  exact ZFCModel.trans (sym_bound (singleton_product_cardinal k))
    (ZFCModel.trans (cross_bound l k j) (ZFCModel.trans (flip_product j g)
      (small_of_equinum (singleton_product_cardinal g))))

theorem Tables.contract (e : Tables M Q T U) (lt : (unitRadius M).le t)
    (lb : (unitRadius M).le b) (p : Times t a c) (q : Times t w d)
    (h : RootTest M U c b d) : RootTest M U a b w := by
  obtain ⟨A,C,i,j,k⟩ := h
  obtain ⟨x,l⟩ := e.value t b.numNat
  obtain ⟨y,m⟩ := e.value t b.denNat
  obtain ⟨z,g⟩ := e.value a b.numNat
  obtain ⟨u,o⟩ := e.value w b.denNat
  have left := e.multiply p b.numNat l g i
  have right := e.multiply q b.denNat m o j
  have le := (e.order b.denNat b.numNat (unit_numer lb) m l).1 lt
  have no : ¬u.le z := fun v => k.2 (right.monotone left le v)
  exact ⟨z,u,g,o,(radius_le_total _ _).resolve_right no,no⟩

theorem Tables.root_output (e : Tables M Q T U) (l : r.le w)
    (h : RootTest M U a b r) : RootTest M U a b w := by
  obtain ⟨x,y,p,q,k⟩ := h
  obtain ⟨z,v⟩ := e.value w b.denNat
  exact ⟨x,z,p,v,k.right (e.compare l b.denNat q v)⟩

end IU1796.History
