module

public import SKR102GaugeInvariantPrefixes
public import SKR102PhysicalMarkedTransverseGauge

@[expose] public section


noncomputable section
open scoped InnerProductSpace
open Micro Set Submodule
namespace SK.PhysicalRenewal.Mehl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One actual finite physical prefix with both its literal gauged
energy basis and its Gram–Schmidt orthonormal basis. -/
structure R102GaugePrefixFrames (f u : ℕ→E) (k : ℕ) where
  S : Submodule ℝ E
  space_eq : S=span ℝ (f '' Iio (2^k))
  enc : Cube k ≃ Fin (2^k)
  energy : Module.Basis (Cube k) ℝ S
  ortho : OrthonormalBasis (Cube k) ℝ S
  energy_at : ∀ i, (energy i:E)=f (enc i)
  ortho_at : ∀ i, (ortho i:E)=u (enc i)

private theorem r102_same_prefix_span_range {k : ℕ} (S : Submodule ℝ E)
    (enc : Cube k≃Fin (2^k)) (f : ℕ→E)
    (v : Cube k→S) (hv : ∀ i,(v i:E)=f (enc i))
    (hS : span ℝ (f '' Iio (2^k))=S) : ⊤≤span ℝ (range v) := by
  have hIm : S.subtype '' range v = f '' Iio (2^k) := by
    ext x
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨enc i,(enc i).isLt,(hv i).symm⟩
    · rintro ⟨j,hj,rfl⟩
      let i := enc.symm ⟨j,hj⟩
      refine ⟨v i,⟨i,rfl⟩,?_⟩
      change (v i:E)=f j
      rw [hv]
      simp only [i,Equiv.apply_symm_apply]
  have hs : Submodule.map S.subtype (span ℝ (range v))=S := by
    rw [Submodule.map_span,hIm,hS]
  have ht : Submodule.map S.subtype (⊤:Submodule ℝ S)=S := by
    rw [Submodule.map_top,S.range_subtype]
  exact le_of_eq ((Submodule.map_injective_of_injective S.injective_subtype) (hs.trans ht.symm)).symm

/-- Construct actual paired frames from the two span identities, keeping
every prefix invariant and correctly sized for the existing Cube-k
dyadic theorem, with no cutoff or model substitution. -/
theorem r102_gauge_physical_prefix_frames (f u : ℕ→E)
    (hf : LinearIndependent ℝ f) (ho : Orthonormal ℝ u)
    (hEq : ∀ m : ℕ,span ℝ (u '' Iio m)=span ℝ (f '' Iio m)) (k : ℕ) :
    Nonempty (R102GaugePrefixFrames f u k) := by
  classical
  let e : Cube k ≃ Fin (2^k) := Fintype.equivOfCardEq (by simp [Cube])
  let S := span ℝ (f '' Iio (2^k))
  let g (i : Cube k) : S := ⟨f (e i),subset_span ⟨e i,(e i).isLt,rfl⟩⟩
  let w (i : Cube k) : S := ⟨u (e i),by
    change u (e i) ∈ span ℝ (f '' Iio (2^k))
    rw [←hEq]
    exact subset_span ⟨e i,(e i).isLt,rfl⟩⟩
  let a : Cube k→ℕ := fun i=>e i
  have ha : Function.Injective a := Fin.val_injective.comp e.injective
  have hg : LinearIndependent ℝ g := by
    apply LinearIndependent.of_comp (f:=S.subtype)
    exact hf.comp a ha
  have gw : Orthonormal ℝ w := S.subtypeₗᵢ.orthonormal_comp_iff.mp (ho.comp a ha)
  have hs := r102_same_prefix_span_range S e f g (fun _=>rfl) rfl
  have ht := r102_same_prefix_span_range S e u w (fun _=>rfl) (hEq _)
  let F := Module.Basis.mk hg hs
  let U := OrthonormalBasis.mk gw ht
  refine ⟨⟨S,rfl,e,F,U,?_,?_⟩⟩
  · intro i
    change ((Module.Basis.mk hg hs) i:E)=_
    rw [Module.Basis.coe_mk]
  · intro i
    change ((OrthonormalBasis.mk gw ht) i:E)=_
    rw [OrthonormalBasis.coe_mk]

end SK.PhysicalRenewal.Mehl
#print axioms SK.PhysicalRenewal.Mehl.r102_gauge_physical_prefix_frames
