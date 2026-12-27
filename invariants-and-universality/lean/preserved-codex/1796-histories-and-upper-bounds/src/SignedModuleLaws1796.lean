import ActionBalance1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {S f m L σ τ d : M.obj} (G : GroupCode M)

theorem RealLine.module_laws (o : RealLine s S f m L)
    (n : NormSpace G s.Q s.R s.f s.g s.w σ d) (u : SignedAction G s.Q s.R S σ τ) :
    ScalarLaws G (positiveCode (0 : MagnitudeCut s)) S f m (positiveCode (1 : MagnitudeCut s)) τ := by
  have m' (a : MagnitudeCut s) {x} (h : M.mem x G.carrier) := n.action.mem G a.valid h
  have t' {y x} (k : M.mem y S) (h : M.mem x G.carrier) := u.action.mem G k h
  constructor
  · intro x hx
    exact (u.pos _ _ n.coeff.zero hx).trans (n.laws.zero _ hx)
  · intro x hx
    unfold positiveCode
    rw [MagnitudeCut.one_obj,u.pos _ _ n.coeff.one hx,n.laws.one _ hx]
  · intro z t x hz ht hx
    obtain ⟨a,b,p⟩ := o.reps hz
    obtain ⟨c,j,q⟩ := o.reps ht
    have val := action_balance G o.signed n u (o.add.2 _ _ _ _ _ _ p q) hx
    apply group_cancel G (t' (o.add.1.closed hz ht) hx)
      (product_mem G (t' hz hx) (t' ht hx)) (m' (b+j) hx)
    rw [val,action_sum G n a c hx,action_sum G n b j hx,
      group_exchange G n.abelian (t' hz hx) (t' ht hx) (m' b hx) (m' j hx),
      action_balance G o.signed n u p hx,action_balance G o.signed n u q hx]
  · intro z t x hz ht hx
    obtain ⟨a,b,p⟩ := o.reps hz
    obtain ⟨c,j,q⟩ := o.reps ht
    have val := action_balance G o.signed n u (o.mul.2 _ _ _ _ _ _ p q) hx
    have py := action_balance G o.signed n u p (t' ht hx)
    have sy (v : MagnitudeCut s) :
        G.prod (joinVal M σ v.obj (joinVal M τ t x)) (joinVal M σ (v*j).obj x)
        = joinVal M σ (v*c).obj x := by
      rw [action_mul G n v j hx,action_mul G n v c hx,
        ← n.laws.dist _ _ _ v.valid (t' ht hx) (m' j hx),action_balance G o.signed n u q hx]
    apply group_cancel G (t' (o.mul.1.closed hz ht) hx) (t' hz (t' ht hx)) (m' (a*j+b*c) hx)
    rw [val,action_sum G n (a*c) (b*j) hx,action_sum G n (a*j) (b*c) hx,
      n.abelian _ _ (m' (a*j) hx) (m' (b*c) hx),← sy b,
      ← assoc G (t' hz (t' ht hx)) (product_mem G (m' b (t' ht hx)) (m' (b*j) hx)) (m' (a*j) hx),
      ← assoc G (t' hz (t' ht hx)) (m' b (t' ht hx)) (m' (b*j) hx),py,
      group_switch G n.abelian (m' a (t' ht hx)) (m' (b*j) hx) (m' (a*j) hx),sy a]
  intro z x y hz hx hy
  obtain ⟨a,b,p⟩ := o.reps hz
  have xy := product_mem G hx hy
  apply group_cancel G (t' hz xy) (product_mem G (t' hz hx) (t' hz hy)) (m' b xy)
  rw [action_balance G o.signed n u p xy,n.laws.dist _ _ _ a.valid hx hy,
    n.laws.dist _ _ _ b.valid hx hy,
    group_exchange G n.abelian (t' hz hx) (t' hz hy) (m' b hx) (m' b hy),
    action_balance G o.signed n u p hx,action_balance G o.signed n u p hy]

end IU1796.History
