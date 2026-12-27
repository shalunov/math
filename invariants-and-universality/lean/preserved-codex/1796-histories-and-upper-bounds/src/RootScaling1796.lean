import RootComparison1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q T U : M.obj} {a b c r s w t d v l : Radius M}

theorem Tables.scaling_bound (e : Tables M Q T U) (lt : Strict (unitRadius M) t)
    (h : raised M U t b.num = frac d) (k : Strict d l) (m : c.le b) :
    RootTest M U t c l := by
  obtain ⟨x,p⟩ := e.value t c.numNat
  obtain ⟨y,q⟩ := e.value l c.denNat
  obtain ⟨z,r'⟩ := e.value d c.denNat
  obtain ⟨i,P,hi,j,g,o⟩ := e.tower b.numNat c.denNat h
  obtain ⟨B,f⟩ := M.cartesian c.num b.den
  have a' := ZFCModel.trans (into_right f b.denPos)
    (ZFCModel.trans (cross_bound m f j) (small_of_equinum g))
  exact ⟨x,y,p,q,(e.rise k c.denNat c.denPos r' q).left
    ((e.order c.numNat hi a' p (o.trans r')).1 lt.1)⟩

theorem Tables.root_mul (e : Tables M Q T U)
    (h : RootTest M U t c l) (k : RootTest M U a c r)
    (p : Times t a v) (q : Times l r w) : RootTest M U v c w := by
  obtain ⟨i,j,u,y,m⟩ := h
  obtain ⟨α,β,z,f,n⟩ := k
  obtain ⟨x,o⟩ := e.value v c.numNat
  obtain ⟨s',g⟩ := e.value w c.denNat
  exact ⟨x,s',o,g,m.mul n (e.multiply p c.numNat u z o) (e.multiply q c.denNat y f g)⟩

theorem Tables.root_dilate (e : Tables M Q T U)
    (lt : Strict (unitRadius M) t) (h : raised M U t b.num = frac d)
    (k : Strict d l) (m : c.le b) (g : RootTest M U a c r)
    (p : Times t a v) (q : Times l s w) (j : Strict r s) : RootTest M U v c w := by
  obtain ⟨u,o⟩ := times_exists l r
  obtain ⟨x,y,i,z,f⟩ := e.root_mul (e.scaling_bound lt h k m) g p o
  obtain ⟨β,n⟩ := e.value w c.denNat
  exact ⟨x,β,i,n,f.right (e.compare (o.increasing q j).1 c.denNat z n)⟩

end IU1796.History
