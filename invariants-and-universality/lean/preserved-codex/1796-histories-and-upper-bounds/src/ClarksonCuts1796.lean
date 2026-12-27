import CutPowers1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R T U p f g x y z w : M.obj} {op : Radius M → Radius M → Radius M → Prop}

def joinVal (M : ZFCModel.{0}) (f x y : M.obj) := M.app f (M.ordered x y)

theorem RealOp.closed (a : RealOp M Q R f op) (hx : M.mem x R) (hy : M.mem y R) :
    M.mem (joinVal M f x y) R := by
  obtain ⟨P,l,m⟩ := a.2.1
  exact (m.2 _ (prod_hit l hx hy)).1

structure Exponent (M : ZFCModel.{0}) (Q R T U p f g : M.obj) : Prop where
  fractions : Fractions M Q
  line : CutLine M Q R
  rows : RowPowers M Q T U
  cut : M.mem p R
  gt : AboveTwo M p
  add : RealOp M Q R f Radius.sum
  map : M.Map g R R
  upper : ∀ x, M.mem x R → PowerCut M U p x (M.app g x)

def pSum (M : ZFCModel.{0}) (f g x y : M.obj) :=
  joinVal M f (M.app g x) (M.app g y)

theorem Exponent.sum_mem (e : Exponent M Q R T U p f g) (hx : M.mem x R) (hy : M.mem y R) :
    M.mem (pSum M f g x y) R :=
  e.add.closed (e.map.2 _ hx).1 (e.map.2 _ hy).1

/-- Rational readback of a sum of two powered lengths. -/
def PairTest (M : ZFCModel.{0}) (U p x y : M.obj) (r : Radius M) :=
  ∃ a b c i j, Bracket M U p x i ∧ Bracket M U p y j ∧ Strict i a ∧ Strict j b ∧
    a.sum b c ∧ Strict c r

theorem Exponent.sum_read (e : Exponent M Q R T U p f g) (hx : M.mem x R)
    (hy : M.mem y R) (r : Radius M) :
    M.mem (frac r) (pSum M f g x y) ↔ PairTest M U p x y r := by
  apply (e.add.2.2 _ _ (e.map.2 _ hx).1 (e.map.2 _ hy).1 r).trans
  constructor
  · rintro ⟨a,b,c,ha,hb,k,n⟩
    obtain ⟨i,d,l⟩ := (e.upper _ hx _).mp ha
    obtain ⟨j,v,t⟩ := (e.upper _ hy _).mp hb
    exact ⟨a,b,c,i,j,l,t,d,v,k,n⟩
  · rintro ⟨a,b,c,i,j,l,t,d,v,k,n⟩
    exact ⟨a,b,c,(e.upper _ hx _).mpr ⟨i,d,l⟩,(e.upper _ hy _).mpr ⟨j,v,t⟩,k,n⟩

/-- z and w are the lengths of the two midpoints, x and y those of
    the two inputs. Compare twice the left sum with the right sum.
    The upper-cut order is reverse inclusion. -/
def ClarksonCuts (M : ZFCModel.{0}) (f g x y z w : M.obj) :=
  M.sub (pSum M f g x y) (joinVal M f (pSum M f g z w) (pSum M f g z w))

def ClarksonProbe (M : ZFCModel.{0}) (U p x y z w : M.obj) :=
  ∀ r : Radius M, PairTest M U p x y r →
    ∃ i j k, PairTest M U p z w i ∧ PairTest M U p z w j ∧ i.sum j k ∧ Strict k r

theorem Exponent.clarkson (e : Exponent M Q R T U p f g) (hx : M.mem x R)
    (hy : M.mem y R) (hz : M.mem z R) (hw : M.mem w R) :
    ClarksonCuts M f g x y z w ↔ ClarksonProbe M U p x y z w := by
  have t := e.sum_mem hz hw
  constructor
  · intro h r hr
    obtain ⟨i,j,k,a,b,m,n⟩ := (e.add.2.2 _ _ t t r).mp (h _ ((e.sum_read hx hy r).mpr hr))
    exact ⟨i,j,k,(e.sum_read hz hw _).mp a,(e.sum_read hz hw _).mp b,m,n⟩
  · intro h u hu
    obtain ⟨r,rfl⟩ := (e.fractions _).mp (((e.line _).mp (e.sum_mem hx hy)).sub _ hu)
    obtain ⟨i,j,k,a,b,m,n⟩ := h _ ((e.sum_read hx hy _).mp hu)
    exact (e.add.2.2 _ _ t t r).mpr
      ⟨i,j,k,(e.sum_read hz hw _).mpr a,(e.sum_read hz hw _).mpr b,m,n⟩

end IU1796.History
