import PowerQuadratic1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M}

theorem principal_two (s : ScalarSystem M) :
    Principal (twoRadius M) ((1 : MagnitudeCut s) + 1) :=
  (Principal.one s).add (Principal.one s) (unit_sum M)

/-- Strictness is needed even when the internal real exponent is
    infinitesimally close to two in the external ordering. -/
theorem power_gap (o : Curve s) :
    ¬ o.atCut (1+1) ≤ (1+1)*(1+1) := by
  let a := twoRadius M
  have e := o.exponent
  have t : Tables M s.Q o.T o.U := ⟨e.fractions,e.rows⟩
  obtain ⟨c,hc,nc⟩ := e.gt
  obtain ⟨v,p⟩ := t.value a a.numNat
  have times := t.pow.step t.base (unitRadius M).numNat (t.first a) p
  have hp := Principal.mul t (principal_two s) (principal_two s) times
  obtain ⟨x,y,hx,hy,k⟩ := doubled_power t hc p
  obtain ⟨l,d,b,j,f⟩ := factor_between k
  obtain ⟨u,z,gu,pu,zu⟩ := t.dilation c.denNat b
  obtain ⟨r,g⟩ := times_exists u v
  obtain ⟨m,w⟩ := t.value r c.denNat
  have lt := (Times.one v).swap.increasing g.swap gu
  have stop := (t.multiply g c.denNat pu hx w).monotone j zu.1 (radius_self _)
  intro h
  have hit := h _ ((hp _).mpr lt)
  obtain ⟨r',r'lt,A,B,_,u',v',_,test,_⟩ := (e.upper _ ((1 : MagnitudeCut s) + 1).valid r).mp hit
  have ba := ((principal_two s _).mp u').1
  have cb : c.le B := (radius_le_total _ _).resolve_right
    (fun bc => nc (((e.line _).mp e.cut).upper _ _ bc v'))
  obtain ⟨i,j',l',q',m'⟩ := t.root_output r'lt.1
    (t.root_base ba ((t.root_compare cb).1 (le_radius (unit_le_two M) ba) test))
  obtain rfl := same_radius (l'.symm.trans hy)
  obtain rfl := same_radius (q'.symm.trans w)
  exact m'.2 (le_radius stop f.1)

theorem quadratic_cost (o : Curve s) (x : MagnitudeCut s) :
    x*x ≤ 1 + o.atCut x := by
  rcases val_compare x 1 with h|h
  · have i := val_mul_both h h
    rw [MagnitudeCut.one_mul] at i
    exact val_trans i (val_left _ _)
  rw [Lean.Grind.Semiring.add_comm]
  exact val_trans (curve_square o h) (val_left _ _)

end IU1796.Lower
