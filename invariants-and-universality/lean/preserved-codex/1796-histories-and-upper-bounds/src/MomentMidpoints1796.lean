import ScalingPairs1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R S f g w P a B Z τ θ L V e : M.obj} (D : GroupCode M)

theorem MomentLength.clarkson (t : DirectStage D Q R S f g w P a Z τ θ L)
    (c : Coefficients M Q R f g w) (ha : M.mem a R) (m : MomentLength D Q R f P Z L B V e) :
    MidpointLaw D e f P τ a ∧ MidpointLaw D e f P θ (M.ordered M.empty a) := by
  have law : MidpointLaw D e f P τ a := by
    intro x y hx hy
    have i := t.scales.1.mem D ha (product_mem D hx hy)
    have j := t.scales.1.mem D ha (product_mem D hx (inverse_mem D hy))
    unfold MidpointTest ClarksonCuts pSum
    rw [m.power _ hx,m.power _ hy,m.power _ i,m.power _ j]
    exact Classical.byContradiction (fun bad => no_fails_addition c.add c.line
      ⟨_,_,_,_,_,_,_,_,_,m.finite D t hx,m.finite D t hy,m.finite D t i,m.finite D t j,
        fun _ hi => t.law _ _ _ hx hy hi,bad⟩)
  refine ⟨law,fun x y hx hy => ?_⟩
  unfold MidpointTest
  rw [t.signed.pos _ _ ha (product_mem D hx hy),
    t.signed.pos _ _ ha (product_mem D hx (inverse_mem D hy))]
  exact law _ _ hx hy

/-- The powered sum is unique for each vector, even for unrelated
    internal enumerations of a nonstandard finite support. -/
theorem MomentLength.determined (t : DirectStage D Q R S f g w P a Z τ θ L)
    (c : Coefficients M Q R f g w) (m : MomentLength D Q R f P Z L B V e)
    {x z} (hx : M.mem x D.carrier) (hz : M.mem z R)
    (r : Total M M.empty M.omega Z Q R f (M.app L x) z) :
    M.app P (M.app e x) = z := by
  rw [m.power _ hx]
  exact total_unique c.add c.line (m.finite D t hx) ⟨t.powers.map D hx,hz,r⟩

end IU1796.History
