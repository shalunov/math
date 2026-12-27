import FiniteScalarTests1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (D : GroupCode M) {Q R S f g w P a Z τ θ L V B e : M.obj}

/-- Failure at this particular sum gives a finite scalar counterexample.
    No failure predicate contains a space, group, or embedding. -/
theorem finite_reduction (t : DirectStage D Q R S f g w P a Z τ θ L)
    (c : Coefficients M Q R f g w) (ha : M.mem a R) (m : MomentLength D Q R f P Z L B V e)
    (sym : ∀ x, M.mem x D.carrier → M.app e (D.inverse x) = M.app e x) :
    (NormSpace D Q R f g w τ e ∧ MidpointLaw D e f P τ a) ∨ ScalarCounterexample M Q R f g B := by
  by_cases failure : ScalarCounterexample M Q R f g B
  · exact .inr failure
  left
  have ev {x} (hx : M.mem x D.carrier) {J : GroupCode M} {i} (hi : M.mem (diagram J i) Z) :=
    ((t.sum.sections _).mp hx).2.1 _ _ hi
  refine ⟨⟨c,t.abelian,⟨c.line,c.add,m.map,(m.zero _ D.unit_mem).mpr rfl,sym,?_⟩,
    t.scales.1,t.identities,?_⟩,?_⟩
  · intro x y hx hy
    have k := product_mem D hx hy
    rw [m.read _ hx,m.read _ hy,m.read _ k]
    apply Classical.byContradiction
    intro bad
    refine failure (.inl ⟨_,_,_,_,_,_,_,m.finite D t hx,m.finite D t hy,m.finite D t k,?_,bad⟩)
    intro i hi
    obtain ⟨J,ρ,b,rfl,_,n,_⟩ := (t.roster _).mp hi
    rw [m.entry D J t hx hi,m.entry D J t hy hi,m.entry D J t k hi]
    unfold recordAt
    rw [t.sum.product _ _ hx hy _ _ hi]
    exact n.norm.triangle _ _ (ev hx hi) (ev hy hi)
  · intro u x hu hx
    have k := t.scales.1.mem D hu hx
    rw [m.read _ hx,m.read _ k]
    apply Classical.byContradiction
    intro bad
    refine failure (.inr (.inl ⟨_,_,_,_,_,_,m.finite D t hx,m.finite D t k,hu,?_,bad⟩))
    intro i hi
    obtain ⟨J,ρ,b,rfl,_,n,_⟩ := (t.roster _).mp hi
    rw [m.entry D J t hx hi,m.entry D J t k hi,t.scales.2 _ _ hu hx _ _ _ hi]
    exact n.homogeneous _ _ hu (ev hx hi)
  · intro x y hx hy
    have i := t.scales.1.mem D ha (product_mem D hx hy)
    have j := t.scales.1.mem D ha (product_mem D hx (inverse_mem D hy))
    unfold MidpointTest ClarksonCuts pSum
    rw [m.power _ hx,m.power _ hy,m.power _ i,m.power _ j]
    exact Classical.byContradiction (fun bad => failure (.inr (.inr
      ⟨_,_,_,_,_,_,_,_,_,m.finite D t hx,m.finite D t hy,m.finite D t i,m.finite D t j,
        fun _ hi => t.law _ _ _ hx hy hi,bad⟩)))

end IU1796.History
