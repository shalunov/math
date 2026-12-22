module
public import StrictRegularRay14
@[expose] public section
noncomputable section
open Set Filter Topology Module
namespace EAC.ResultI.StrictCone
variable {n : ℕ}

/-- A dominant row projection on a closed set in a two-dimensional linear
span is an isomorphism onto the entire base. In particular the complex
inverse is linear and recovers the closed set, not only its linear span. -/
theorem linear_sheet {X : Set (Vec n)} {A : Rows 2 n} (hx : ClosedPrime X)
    (hd : finrank ℂ (Submodule.span ℂ X) = 2) (dom : Dominant X (addMap A)) :
    ∃ s : Vec 2 →ₗ[ℂ] Vec n, (∀ y, s y ∈ X ∧ addMap A (s y) = y) ∧
      ∀ x ∈ X, s (addMap A x) = x := by
  classical
  let H := Submodule.span ℂ X
  let F := integralRows A
  let G := F.comp H.subtype
  have full : H.map F = ⊤ := by
    rw [Submodule.map_span]
    have e : (F : Vec n → Vec 2) = addMap A := funext (integralRows_apply A)
    rw [e]
    exact dominant_spans dom
  have surj : Function.Surjective G := by
    apply LinearMap.range_eq_top.mp
    simpa [G,LinearMap.range_comp] using full
  have dim : finrank ℂ H = finrank ℂ (Vec 2) := by simpa using hd
  let E := LinearEquiv.ofBijective G ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr surj,surj⟩
  let s := H.subtype.comp E.symm.toLinearMap
  have right (y : Vec 2) : addMap A (s y) = y :=
    (integralRows_apply A (s y)).symm.trans (E.apply_symm_apply y)
  have left (x : Vec n) (hz : x ∈ X) : s (addMap A x) = x := by
    let z : H := ⟨x,Submodule.subset_span hz⟩
    change (E.symm (addMap A x) : Vec n) = _
    rw [← integralRows_apply]
    exact congrArg Subtype.val (E.symm_apply_apply z)
  refine ⟨s,fun y => ⟨?_,right y⟩,left⟩
  apply hx.2.1
  intro f hf hz
  exact dom _ (hf.comp s (fun j => poly_linear ((LinearMap.proj j).comp s)))
    (fun x hX => by simpa only [left x hX] using hz x hX) y

def imaginaryBase (v : Fin 2 → ℝ) : Vec 2 := fun j => Complex.I * (v j : ℂ)
def realTrace (s : Vec 2 → Vec n) (v : Fin 2 → ℝ) : Fin n → ℝ :=
  fun i => (s (imaginaryBase v) i).re

theorem realTrace_kernel {s : Vec 2 → Vec n} {A : Rows 2 n} {v : Fin 2 → ℝ}
    (hv : addMap A (s (imaginaryBase v)) = imaginaryBase v) (j : Fin 2) :
    wt (A j) (realTrace s v) = 0 := by
  have hh := congrArg Complex.re (congrFun hv j)
  simpa [addMap,lin,wt,realTrace,imaginaryBase,Complex.mul_re] using hh

/-- If the inverse is linear, its real trace on imaginary parameters is
odd, and an entire open set of parameters lies on one chosen regular
tropical half-ray (zero trace included in its closure). -/
theorem linear_contact {W : Set (Point 3)} {A : Rows 2 3} (hc : ClosedG W)
    (hd : ¬ AtLeast W Prod.snd 2) {w : Fin 3 → ℝ} (hw : w ∈ RegularFlat W A) (hn : w ≠ 0)
    (s : Vec 2 →ₗ[ℂ] Vec 3) (right : ∀ y, addMap A (s y) = y) :
    ∃ B : Set (Fin 2 → ℝ), B.Nonempty ∧ IsOpen B ∧ ∀ v ∈ B,
      realTrace s v ∈ closure (RegularFlat W A) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by by_contra! H; exact hn (funext H)
  let f (v : Fin 2 → ℝ) : ℝ := realTrace s v i / w i
  have eq (v) : realTrace s v = (f v) • w := by
    obtain ⟨t,ht⟩ := regular_kernel_radial hc hd hw hn (realTrace s v) (realTrace_kernel (right (imaginaryBase v)))
    have e : f v = t := by simp [f,ht,hi]
    rwa [e]
  have neg (v) : f (-v) = -f v := by
    have he : imaginaryBase (-v) = -imaginaryBase v := by ext j <;> simp [imaginaryBase]
    simp [f,realTrace,he,neg_div]
  by_cases hpos : ∃ v, 0 < f v
  · have ct : Continuous f := by
      have hs : Continuous (fun x => s x) := s.toContinuousLinearMap.continuous
      have ct0 : Continuous imaginaryBase := by unfold imaginaryBase; fun_prop
      exact (Complex.continuous_re.comp ((continuous_apply i).comp (hs.comp ct0))).div_const _
    refine ⟨f ⁻¹' Ioi 0,hpos,isOpen_Ioi.preimage ct,fun v hv => ?_⟩
    rw [eq v]
    exact subset_closure (regular_smul hw hv)
  · push Not at hpos
    refine ⟨univ,univ_nonempty,isOpen_univ,fun v _ => ?_⟩
    have e : f v = 0 := by have h := hpos (-v); rw [neg] at h; linarith [hpos v]
    rw [eq v,e,zero_smul]
    exact regular_zero_closure hw

/-- Complete ordinary-contact branch for a planar initial component in
dimension three; both the analytic sheet and its open contact region
are derived from the literal good-direction witness. -/
theorem ordinary_three_planar {W V : Set (Point 3)} {X : Set (Vec 3)} {R : Point 3 → Prop}
    (h : FiberModel V R W) (hx : InitialComponent V X)
    (small : Submodule.span ℂ X ≠ ⊤) (gd : GoodDirection W X) : OrdinarySheet W X := by
  obtain ⟨A,hi,hd,reg⟩ := gd
  have low := finrank_span_lower hx.2.2.2.1
  have hi' := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr small)
  simp at hi'
  obtain ⟨s,hs,hl⟩ := linear_sheet hx.2.1 (by omega) hd
  obtain ⟨w,hw,hn⟩ := regular_nonzero reg (positive_tropical_weight h.closed h.irred h.codim.1)
  obtain ⟨B,ne,op,contact⟩ := linear_contact h.closed h.codim.2 hw hn s (fun y => (hs y).2)
  refine ⟨A,hi,hd,univ,isOpen_univ,s,?_,B,ne,op,fun v hv => ⟨Set.mem_univ _,contact v hv⟩⟩
  intro y _
  exact ⟨s.toContinuousLinearMap.analyticAt y,(hs y).1,(hs y).2,mem_of_superset self_mem_nhdsWithin (fun x hx => hl x hx)⟩

end EAC.ResultI.StrictCone
end
