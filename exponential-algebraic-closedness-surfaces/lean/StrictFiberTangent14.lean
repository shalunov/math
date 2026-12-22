module
public import StrictRadialTangent14
@[expose] public section
noncomputable section
open Set Filter Topology Module
namespace EAC.ResultI.StrictCone
variable {n k : ℕ} {X : Set (Vec n)} {V W : Set (Point n)}

def chartTangent (s : Vec 2 → Vec n) (y : Vec 2) : Submodule ℂ (Vec n) :=
  (fderiv ℂ s y).toLinearMap.range

theorem tangent_within_span {B : Rows 2 n} {s : Vec 2 → Vec n} {O : Set (Vec 2)}
    (op : IsOpen O) (br : BranchOver X B O s) {y} (hy : y ∈ O) :
    chartTangent s y ≤ Submodule.span ℂ X := by
  rintro _ ⟨v,rfl⟩
  by_contra h
  obtain ⟨f,ne,zero⟩ := Submodule.exists_le_ker_of_notMem h
  let Q := f.toContinuousLinearMap
  have eq : Q ∘ s =ᶠ[𝓝 y] (fun _ => (0:ℂ)) := by
    filter_upwards [op.mem_nhds hy] with v hv
    exact zero (Submodule.subset_span (br v hv).2.1)
  have h := ((Q.hasFDerivAt.comp y (br y hy).1.differentiableAt.hasFDerivAt).congr_of_eventuallyEq eq.symm).unique
    (hasFDerivAt_const (𝕜 := ℂ) (0:ℂ) y)
  exact ne (congrArg (fun L : Vec 2 →L[ℂ] ℂ => L v) h)

theorem integral_tangent_top {s : Vec 2 → Vec n} {y} (a : AnalyticAt ℂ s y) {A : Rows 2 n}
    (inj : Function.Injective (fderiv ℂ (fun v => addMap A (s v)) y)) :
    (chartTangent s y).map (integralRows A) = ⊤ := by
  let F := (integralRows A).toContinuousLinearMap
  have eq : (fun v => addMap A (s v)) = F ∘ s :=
    funext fun v => (integralRows_apply A (s v)).symm
  have der : HasFDerivAt (F ∘ s) (F.comp (fderiv ℂ s y)) y :=
    F.hasFDerivAt.comp y a.differentiableAt.hasFDerivAt
  rw [eq,der.fderiv] at inj
  change Function.Injective ((integralRows A).comp (fderiv ℂ s y).toLinearMap) at inj
  rw [chartTangent,← LinearMap.range_comp]
  exact LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj)

theorem dominant_row_witness {A : Rows k n} (one : AtLeast X (addMap A) 1) :
    ∃ i, ∃ x ∈ X, lin (A i) x ≠ 0 := by
  obtain ⟨t,dom⟩ := one
  refine ⟨t 0,?_⟩
  by_contra! none
  exact one_ne_zero (dom _ (Poly.x 0) none (fun _ => 1))

theorem tangent_row_dominant {H : Submodule ℂ (Vec n)} {A : Rows k n} {x : Vec n}
    (hx : x ∈ H) {j : Fin k} (ne : lin (A j) x ≠ 0) :
    AtLeast (H : Set (Vec n)) (addMap A) 1 := by
  refine ⟨⟨fun _ => j,fun _ _ _ => Subsingleton.elim ..⟩,fun f _ vanish y => ?_⟩
  let t := y 0 / lin (A j) x
  have eq : (fun _ : Fin 1 => addMap A (t • x) j) = y := by
    funext i
    rw [← integralRows_apply,map_smul,Pi.smul_apply,smul_eq_mul,integralRows_apply]
    exact (div_mul_cancel₀ _ ne).trans (congrArg y (Subsingleton.elim 0 i))
  rw [← eq]
  exact vanish (t • x) (H.smul_mem _ hx)

/-- The exact initial cone admits a genuine analytic tangent plane of
complex rank two on which all rational two-row dominant projections remain
dominant and the *same* original FiberTest holds, for all k at once. -/
theorem fiber_test_on_tangent (hx : InitialComponent V X) (ft : FiberTest W X) :
    ∃ (B : Rows 2 n) (t : Fin 2 → ℝ) (O : Set (Vec 2)) (s : Vec 2 → Vec n),
      IsOpen O ∧ imaginaryBase t ∈ O ∧ BranchOver X B O s ∧
      let T := chartTangent s (imaginaryBase t)
      finrank ℂ T = 2 ∧ T ≤ Submodule.span ℂ X ∧ s (imaginaryBase t) ∈ T ∧
      (∀ A : Rows 2 n, Dominant X (addMap A) ↔ T.map (integralRows A) = ⊤) ∧
      FiberTest W (T : Set (Vec n)) := by
  classical
  obtain ⟨i,di⟩ := hx.2.2.2.1
  let B : Rows 2 n := fun j => (1 : Rows n n) (i j)
  have bd : Dominant X (addMap B) := by
    have eq (x : Vec n) : addMap B x = fun j => x (i j) :=
      funext fun j => congrFun (add_one x) (i j)
    exact fun f pf vanish y => di f pf (fun x hX => (congrArg f (eq x)).symm.trans (vanish x hX)) y
  let J := {a : Row n // ∃ x ∈ X, lin a x ≠ 0}
  have : Countable J := inferInstanceAs (Countable (Subtype _))
  have poly (a : J) : Poly (lin a.val) := by
    let C : Rows 1 n := fun _ => a.val
    have H := poly_linear ((LinearMap.proj (0 : Fin 1)).comp (integralRows C))
    change Poly (fun x => integralRows C x 0) at H
    have e : (fun x => integralRows C x 0) = lin a.val := funext fun x => congrFun (integralRows_apply C x) 0
    exact e ▸ H
  obtain ⟨t,O,s,op,hy,br,avo,rank⟩ := simultaneous_tangent_avoid (fun a : J => lin a.val) poly
    (fun a => a.2) hx.2.1 hx.2.2.2.2.1 bd
  let y := imaginaryBase t
  let T := chartTangent s y
  have spanle : T ≤ Submodule.span ℂ X := tangent_within_span op br hy
  have onrad : s y ∈ T := ⟨y,radial_tangent br hx.2.2.2.2.2 hy⟩
  have two (A : Rows 2 n) (ha : Dominant X (addMap A)) : T.map (integralRows A) = ⊤ :=
    integral_tangent_top (br _ hy).1 (rank A ha)
  have low := Submodule.finrank_map_le (integralRows B) T
  rw [two B bd] at low
  have upper : finrank ℂ T ≤ 2 := by
    change finrank ℂ ((fderiv ℂ s y).toLinearMap.range) ≤ 2
    calc _ ≤ finrank ℂ (Vec 2) := LinearMap.finrank_range_le _
         _ = 2 := by simp
  refine ⟨B,t,O,s,op,hy,br,le_antisymm upper (by simpa using low),spanle,onrad,fun A => ⟨two A,?_⟩,?_⟩
  · intro on
    apply projected_dominance hx.2.1 hx.2.2.2.2.2
    apply top_unique
    rw [← on]
    exact Submodule.map_mono spanle
  intro k hk hkn A ha
  rcases ft k hk hkn A ha with ⟨one,c⟩|c
  · obtain ⟨j,x,hx,hv⟩ := dominant_row_witness one
    exact Or.inl ⟨tangent_row_dominant onrad (avo ⟨A j,x,hx,hv⟩),c⟩
  · exact Or.inr c

end EAC.ResultI.StrictCone
end
