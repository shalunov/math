import RatioSet1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {s : ScalarSystem M} {N J n i : M.obj} {x y z : MagnitudeCut s}

theorem ratio_growth (h : Counts s N J) (o : Curve s) (b : MagnitudeCut s) :
    ∃ r, Ratio o J r ∧ ¬ r ≤ b := by
  let t : MagnitudeCut s := 1+1
  have nt : t ≠ 0 := double_positive s
  have one : Ratio o J 1 := ⟨1,h.one,val_nonzero s,by rw [o.one]; grind⟩
  obtain ⟨q,k⟩ := val_solve (prod_ne_zero nt nt) (o.atCut t)
  have rq : Ratio o J q := ⟨t,h.next (x := 1) h.one,nt,k⟩
  have big : ¬ q ≤ 1 := by
    intro le
    apply power_gap o
    have j := val_mul (t*t) le
    rw [k,Lean.Grind.Semiring.mul_one] at j
    exact j
  have nq : q ≠ 0 := fun e => big (e.symm ▸ val_zero _)
  apply byContradiction
  intro no
  have upper (x) (hx : Ratio o J x) : x ≤ b := byContradiction fun u => no ⟨_,hx,u⟩
  obtain ⟨A,f,j⟩ := ratio_set o J
  obtain ⟨a,u,r,w⟩ := cut_sup s.coeff.add.1 ((s.coeff.line _).mp b.valid)
    (fun _ g => (s.coeff.line _).mp (f _ g)) (fun x hx => upper ⟨_,f _ hx⟩ ((j _).mp hx))
  let v : MagnitudeCut s := ⟨a,(s.coeff.line _).mpr u⟩
  have up (x) (hx : Ratio o J x) : x ≤ v := r _ ((j _).mpr hx)
  have nv := val_notzero (up 1 one) (val_nonzero s)
  obtain ⟨d,eq⟩ := val_solve nq v
  have le (x) (hx : Ratio o J x) : x ≤ d := val_cancel_mul nq (by
    rw [eq]; exact up _ (Ratio.mul h rq hx))
  have g : v ≤ d := w _ ((s.coeff.line _).mp d.valid) (fun _ hx => le ⟨_,f _ hx⟩ ((j _).mp hx))
  have l := val_mul q g
  rw [eq,MagnitudeCut.mul_comm] at l
  exact big (val_cancel_mul nv (by rw [Lean.Grind.Semiring.mul_one]; exact l))

theorem row_scale (h : Counts s N J) (o : Curve s) (e : MagnitudeCut s) (ne : e ≠ 0) :
    ∃ n, ∃ hn : M.mem n M.omega, M.mem M.empty n ∧ ∃ a : MagnitudeCut s, a ≠ 0 ∧
      h.get hn*(a*a) = 1+1 ∧ ¬ o.atCut e ≤ h.get hn*o.atCut a := by
  obtain ⟨b,f⟩ := val_solve (o.positive ne) (1+1)
  obtain ⟨r,⟨x,hx,nx,t⟩,nr⟩ := ratio_growth h o b
  have m := h.mul (x := 1+1) (y := x*x) (h.next (x := 1) h.one) (h.mul (x := x) (y := x) hx hx)
  obtain ⟨n,hn,z⟩ := (h.image _).mp m
  have d : h.get hn = (1+1)*(x*x) := MagnitudeCut.unique z
  obtain ⟨a,k⟩ := val_inverse nx
  have l : h.get hn*(a*a) = 1+1 := by rw [d]; grind
  have n' : M.mem M.empty n := by
    rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 hn with u|u|u
    · subst n
      rw [h.zero,Lean.Grind.Semiring.zero_mul] at l
      exact (double_positive s l.symm).elim
    · exact u
    exact (M.laws.empty_spec _ u).elim
  have na : a ≠ 0 := by
    rintro rfl
    rw [Lean.Grind.Semiring.zero_mul] at k
    exact val_nonzero s k.symm
  refine ⟨n,hn,n',a,na,l,?_⟩
  intro le
  apply nr
  apply val_cancel_mul (o.positive ne)
  rw [f,MagnitudeCut.mul_comm]
  have q := val_mul r le
  have w : o.atCut a * o.atCut x = 1 := by rw [← o.mul,k,o.one]
  have v : r*(h.get hn * o.atCut a) = 1+1 := by
    rw [d,show r*((1+1)*(x*x)*o.atCut a) = (1+1)*(o.atCut a*(x*x*r)) by grind,t,w,
      Lean.Grind.Semiring.mul_one]
  rw [v] at q
  exact q

end IU1796.Lower
