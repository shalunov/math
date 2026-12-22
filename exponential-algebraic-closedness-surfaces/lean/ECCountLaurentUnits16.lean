module
public import SlabSpread14
public import WeightedLeafSymbolicClock16
@[expose] public section
noncomputable section
open Set Polynomial AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative.Slab Leaf16.Clock
variable {K L:Type}[Field K][Field L]{m:ℕ}
def coordWeight (j:Fin m): (Fin m→ℤ) →+ ℝ:=
  (Int.castAddHom ℝ).comp (Pi.evalAddMonoidHom _ j)
theorem support_unit_iff (f:LaurentRing K m):
    IsUnit f ↔ ∃a, f.coeff.support={a}:=by
  constructor
  · intro hu
    obtain ⟨g,inv⟩:=isUnit_iff_exists_inv.mp hu
    have ng:g≠0:=fun e=>one_ne_zero (inv.symm.trans (by simp [e]))
    obtain ⟨a,ha⟩:=support_ne hu.ne_zero
    refine ⟨a,Finset.eq_singleton_iff_unique_mem.mpr ⟨ha,?_⟩⟩
    intro b hb
    funext j
    let w:=@coordWeight m j
    have zero:=congrArg (directionalWidth w) inv
    rw [width_mul w hu.ne_zero ng,width_one] at zero
    have wg:=width_nonneg w ng
    have aw:=le_topWeight w ha
    have bw:=le_topWeight w hb
    have na:=le_topWeight (-w) ha
    have nb:=le_topWeight (-w) hb
    change -w a ≤ _ at na
    change -w b ≤ _ at nb
    unfold directionalWidth at zero wg
    have eq:w b=w a:=by linarith
    change (b j:ℝ)=(a j:ℝ) at eq
    exact_mod_cast eq
  · rintro ⟨a,ha⟩
    have h:a∈f.coeff.support:=ha ▸ Finset.mem_singleton_self a
    have hf:f=single a (f.coeff a):=coeff_injective (Finsupp.eq_single_iff.mpr ⟨ha.subset,rfl⟩)
    exact hf ▸ unit_single' a (Finsupp.mem_support_iff.mp h)
theorem unit_of_matching_support {f:LaurentRing K m}{g:LaurentRing L m}
    (eq:f.coeff.support=g.coeff.support):IsUnit f ↔ IsUnit g:=by
  rw [support_unit_iff,support_unit_iff,eq]
end EAC.ResultI.Weighted15.Block16
end
