module
public import StrictMonomialCorner15
@[expose] public section
noncomputable section
open Set Filter Topology Module
namespace EAC.ResultI.StrictCone
variable {d n k r : ℕ}
theorem ker_le_complex_range (A : Rows k n) (C : Rows n r)
    (h : (realRows A).ker ≤ (realRows C).range) :
    (integralRows A).ker ≤ (integralRows C).range := by
  intro z hz
  have he := (integralRows_apply A z).symm.trans (show integralRows A z = 0 from hz)
  have zeroRe : (fun j => (z j).re) ∈ (realRows A).ker := by
    apply funext; intro j
    have eq := congrArg Complex.re (congrFun he j)
    simpa [realRows_coord,wt,addMap,lin,Complex.mul_re] using eq
  have zeroIm : (fun j => (z j).im) ∈ (realRows A).ker := by
    apply funext; intro j
    have eq := congrArg Complex.im (congrFun he j)
    simpa [realRows_coord,wt,addMap,lin,Complex.mul_im] using eq
  obtain ⟨u,hu⟩ := h zeroRe
  obtain ⟨v,hv⟩ := h zeroIm
  refine ⟨liftWeight u + Complex.I • liftWeight v,?_⟩
  rw [map_add,map_smul,rows_lift,rows_lift,hu,hv]
  funext j
  apply Complex.ext <;> simp [liftWeight,Complex.mul_re,Complex.mul_im]

/-- A single actual normal-crossings corner of the calibrated residue type
implies the original GoodDirection: it is enough for its integer order
vectors to be independent modulo the true two-dimensional tangent plane.
The result does not assume a tropically regular corner, nor a fan. -/
theorem good_direction_of_corner {W V : Set (Point (d+2))} {X : Set (Vec (d+2))} {R}
    (fib : FiberModel V R W) (hx : InitialComponent V X)
    (H : Submodule ℂ (Vec (d+2))) (h2 : finrank ℂ H = 2) (sub : H ≤ Submodule.span ℂ X)
    (C : Rows (d+2) d) (corner : MonomialCorner W C)
    (trans : Function.Injective (H.mkQ.comp (integralRows C))) : GoodDirection W X := by
  have ci : Function.Injective (integralRows C) := fun a b eq => trans (congrArg H.mkQ eq)
  have ri : Function.Injective (realRows C) := by
    intro a b eq
    have eq' := ci ((rows_lift C a).trans ((congrArg liftWeight eq).trans (rows_lift C b).symm))
    exact funext fun j => Complex.ofReal_injective (congrFun eq' j)
  obtain ⟨A,hi,active,flat⟩ := corner_regular_flat fib.irred.1 fib.closed.1 (by simpa using fib.codim.2)
    corner ri
  let F := (integralRows A).comp H.subtype
  have ker : (integralRows A).ker ≤ (integralRows C).range := ker_le_complex_range A C flat.le
  have fi : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro v hv
    obtain ⟨z,hz⟩ := ker (show (v : Vec (d+2)) ∈ (integralRows A).ker from hv)
    have zero : H.mkQ (integralRows C z) = 0 :=
      (Submodule.Quotient.mk_eq_zero H).mpr (hz ▸ v.property)
    have zz : z = 0 := trans (zero.trans (map_zero (H.mkQ.comp (integralRows C))).symm)
    apply Subtype.ext
    change (v : Vec (d+2)) = 0
    exact hz.symm.trans (by rw [zz,map_zero])
  have dim : finrank ℂ H = finrank ℂ (Vec 2) := by simpa using h2
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp fi
  have all : H.map (integralRows A) = ⊤ := by
    simpa [F,LinearMap.range_comp] using LinearMap.range_eq_top.mpr onto
  refine ⟨A,hi,projected_dominance hx.2.1 hx.2.2.2.2.2 ?_,active⟩
  apply top_unique
  rw [← all]
  exact Submodule.map_mono sub

end EAC.ResultI.StrictCone
end
