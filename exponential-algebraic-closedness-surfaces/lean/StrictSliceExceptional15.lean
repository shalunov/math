module
public import StrictGenericPrincipal15
@[expose] public section
noncomputable section
open Set Filter Topology Module MvPolynomial Cardinal
open scoped Classical
namespace EAC.ResultI.StrictCone
variable {d : ℕ} {V W : Set (Point (d+2))} {R : Point (d+2) → Prop}

/-- Make the countable exceptional loci explicit before choosing the complex
point. On their complement the full slice bound holds pointwise. -/
theorem slice_upper_countable_tests (fib : FiberModel V R W) (H : Submodule ℂ (Vec (d+2)))
    (plane : finrank ℂ H=2) (ft : FiberTest W (H : Set (Vec (d+2)))) :
    ∃ Q : MatrixTest (d+2) → MvPolynomial (Signals (d+2)) ℂ,
    (∀ j, ∃ p∈W,eval (signals p) (Q j)≠0) ∧
    ∀ w, (∀ j,eval (signals w) (Q j)≠0) → SliceUpperAt W H w := by
  classical
  let n := d+2
  have up : ¬AtLeast W Prod.snd (d+1) := by simpa using fib.codim.2
  apply with_generic fib.irred
  intro K _ _ _ q hq
  choose P pn test using fun j : MatrixTest n => one_projection_test fib.closed fib.irred hq up j.2.2.1 j.2.2.2
  refine ⟨P,fun j => ?_,?_⟩
  · by_contra! hn
    exact pn j ((signal_equations fib.closed hq id (P j)).mpr hn)
  intro w nz
  have fibre (k r : ℕ) (A : Rows k n) (dim : CharDim W A r) (s : ℕ) (big : d<r+s) :
      ¬ AtLeast {p ∈ W | monMap A p.2 = monMap A w.2} Prod.snd s := by
    obtain ⟨iA,dh⟩ := dim
    rintro ⟨iB,domB⟩
    let A' : Rows r n := fun j => A (iA j)
    let B : Rows s n := fun j => (1 : Rows n n) (iB j)
    let T : MatrixTest n := ⟨r,s,A',B⟩
    apply test T w (nz T) dh big
    intro f hf hz x
    apply domB f hf _ x
    intro p hp
    have e : monMap B p.2 = fun j => p.2 (iB j) := funext fun j => congrFun (mon_one p.2) (iB j)
    exact (congrArg f e).symm.trans (hz p ⟨hp.1,funext fun j => congrFun hp.2 (iA j)⟩)
  intro k A proper hi S μ x y b ah yh K' _ _ u v g₁ g₂
  obtain ⟨r,cr,test⟩ := proper_dimension_test ft fib.irred.1 A proper hi
  have rle := toric_image_dimension_le fib.closed fib.irred up cr
  have ale := Submodule.finrank_map_le (integralRows A) H
  have add := additive_affine_slice_degree μ x H A b ah K' u g₁
  have mul := fieldTuple_degree_bound (fibre k r A cr (d-r+1) (by omega)) v (fun Q zero =>
    g₂ ((mem_torusGermIdeal μ y Q).mpr (yh.mono (fun t ht => zero (y t) ht))))
  have h := (joint_degree_sum K' u v).trans (add_le_add add mul)
  have ar : (finrank ℂ H-finrank ℂ (H.map (integralRows A)))+(d-r)≤d+2-k := by omega
  exact h.trans (by exact_mod_cast ar)

end EAC.ResultI.StrictCone
end
