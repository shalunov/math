module
public import StrictFiberTangent14
public import StrictGermFiberRank15
@[expose] public section
noncomputable section
open Set Filter Topology Module MvPolynomial
namespace EAC.ResultI.StrictCone
variable {n k : ℕ}

/-- An affine image of a finite-dimensional complex vector space has no
algebraically independent coordinate tuple longer than its dimension. -/
theorem affine_image_dimension {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (b : Vec n) (L : M →ₗ[ℂ] Vec n) (e : ℕ) (hi : finrank ℂ M < e) :
    ¬AtLeast {p : Point n | ∃ m : M, p.2 = b + L m} Prod.snd e := by
  rintro ⟨j,dom⟩
  let P : Vec n →ₗ[ℂ] Vec e := LinearMap.pi (fun i => LinearMap.proj (j i))
  let F := P.comp L
  have bad : F.range ≠ ⊤ := by
    intro eq
    have h := LinearMap.finrank_range_le F
    rw [eq] at h
    have ee : e ≤ finrank ℂ M := by simpa using h
    omega
  obtain ⟨v,_,hv⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr bad)
  obtain ⟨g,ne,zero⟩ := Submodule.exists_le_ker_of_notMem hv
  let f (u : Vec e) := g (u - P b)
  have pol : Poly f := (poly_linear g).comp (fun u => u - P b) fun i =>
    (Poly.x i).sub (Poly.c _)
  have vanish (p : Point n) (hp : ∃ m : M, p.2 = b + L m) :
      f (fun i => p.2 (j i)) = 0 := by
    obtain ⟨m,hm⟩ := hp
    change g (P p.2 - P b) = 0
    rw [hm,map_add,add_sub_cancel_left]
    exact zero ⟨m,rfl⟩
  have h := dom f pol vanish (v + P b)
  exact ne (by simpa [f] using h)

/-- Actual additive germ degree: a translate of H with the A-rows held
constant has at most dim ker(A|H) algebraically independent components
in every field realization of its germ ideal. -/
theorem additive_affine_slice_degree {T : Type} (μ : Filter T) (x : T → Vec n)
    (H : Submodule ℂ (Vec n)) (A : Rows k n) (b : Vec n)
    (within : ∀ᶠ t in μ, x t - b ∈ H ∧ addMap A (x t) = addMap A b)
    (K : Type) [Field K] [Algebra ℂ K] (z : Fin n → K)
    (germ : ∀ P : MvPolynomial (Fin n) ℂ, (∀ᶠ t in μ, eval (x t) P = 0) → aeval z P = 0) :
    Algebra.trdeg ℂ (IntermediateField.adjoin ℂ (range z)) ≤
      (finrank ℂ H - finrank ℂ (H.map (integralRows A)) : ℕ) := by
  let F := (integralRows A).comp H.subtype
  let L : F.ker →ₗ[ℂ] Vec n := H.subtype.comp F.ker.subtype
  have dims := F.finrank_range_add_finrank_ker
  have eq : F.range = H.map (integralRows A) := by simp [F,LinearMap.range_comp]
  rw [eq] at dims
  have bound := affine_image_dimension (M := ↥F.ker) b L (finrank ℂ H - finrank ℂ (H.map (integralRows A)) + 1) (by omega)
  apply fieldTuple_degree_bound bound z
  intro P vanish
  apply germ
  filter_upwards [within] with t ht
  let u : H := ⟨x t-b,ht.1⟩
  have ker : u ∈ F.ker := by
    change integralRows A (x t-b) = 0
    rw [map_sub,integralRows_apply,integralRows_apply,ht.2,sub_self]
  exact vanish (0,x t) ⟨⟨u,ker⟩,by change x t = b + (x t-b); abel⟩

theorem proper_dimension_test {W : Set (Point n)} {H : Submodule ℂ (Vec n)}
    (ft : FiberTest W (H : Set (Vec n))) (wn : W.Nonempty)
    (A : Rows k n) (proper : k < n) (ind : Indep A) :
    ∃ r, CharDim W A r ∧ k ≤ finrank ℂ (H.map (integralRows A)) + r := by
  by_cases pos : 0 < k
  · rcases ft k pos proper A ind with ⟨one,c⟩|c
    · obtain ⟨j,x,hx,nz⟩ := dominant_row_witness one
      have non : integralRows A x ≠ 0 := fun e => nz (by simpa [integralRows_apply,addMap] using congrFun e j)
      have hpos : 0 < finrank ℂ (H.map (integralRows A)) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨integralRows A x,⟨x,hx,rfl⟩⟩,fun he => non (congrArg Subtype.val he)⟩
      exact ⟨k-1,c,by omega⟩
    · exact ⟨k,c,by omega⟩
  · obtain ⟨w,hw⟩ := wn
    refine ⟨0,⟨⟨Fin.elim0,fun i => i.elim0⟩,fun f _ zero y => ?_⟩,by omega⟩
    have eq : y = (fun j : Fin 0 => monMap A w.2 (Fin.elim0 j)) := funext (fun j => j.elim0)
    rw [eq]; exact zero w hw

end EAC.ResultI.StrictCone
end
