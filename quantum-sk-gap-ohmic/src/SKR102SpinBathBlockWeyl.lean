module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section


noncomputable section
open Set
open scoped InnerProductSpace ENNReal lp BigOperators Classical
namespace SK.PhysicalRenewal.Mehl

variable {S J : Type*}
 
/-- The one physical bath fiber, definitionally the established FiniteBathFock. -/
abbrev R102BathSector (J : Type*) := lp (fun _ : J→ℕ => ℝ) 2


/-- Independent common product coordinates. Instantiating S=Cube n is
definitionally the exact R102SpinBath once the original model is imported. -/
abbrev R102BlockBath (S J : Type*) := lp (fun _ : S×(J→ℕ) => ℝ) 2

theorem r102_lp_square_iff {I : Type*} (u : I→ℝ) :
    Summable (fun i=>(u i)^2) ↔ Memℓp u 2 := by
  rw [memℓp_gen_iff (by simp : 0 < (2:ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, ←Nat.cast_ofNat (R:=ℝ) (n:=2),Real.rpow_natCast,
    Real.norm_eq_abs,sq_abs]

theorem r102_scalar_lp_summable {I : Type*} (u : lp (fun _ : I=>ℝ) 2) :
    Summable (fun q=>(u q)^2) :=
  (r102_lp_square_iff _).mpr (lp.memℓp u)

private theorem r102_scalar_lp_norm_sq {I : Type*} (u : lp (fun _ : I=>ℝ) 2) :
    ‖u‖^2=∑' q,(u q)^2 := by
  simpa only [ENNReal.toReal_ofNat,←Nat.cast_ofNat (R:=ℝ) (n:=2),Real.rpow_natCast,
    Real.norm_eq_abs,sq_abs] using lp.norm_rpow_eq_tsum (by simp : 0<(2:ℝ≥0∞).toReal) u

/-- Take literal spin block without relabeling any occupations. -/
def r102CubeBathSlice (s : S) (u : R102BlockBath S J) : R102BathSector J :=
  ⟨fun q=>u (s,q),(r102_lp_square_iff _).mp
    ((r102_scalar_lp_summable u).comp_injective
      (show Function.Injective (fun q : J→ℕ=>(s,q)) from fun _ _ h=>congrArg Prod.snd h))⟩

/-- Assemble the finite orthogonal direct sum into the same full original
spin bath space, with the actual occupation coordinate unchanged. -/
def r102CubeBathAssemble [Fintype S] (u : S→R102BathSector J) : R102BlockBath S J :=
  ⟨fun p=>u p.1 p.2,(r102_lp_square_iff _).mp
    ((summable_prod_of_nonneg (fun _ : (S×(J→ℕ))=>sq_nonneg _)).mpr
      ⟨fun s=>r102_scalar_lp_summable (u s),
        summable_of_hasFiniteSupport (Set.toFinite _)⟩)⟩

@[simp] theorem r102_cube_bath_slice_at (s : S) (u : R102BlockBath S J) (q : J→ℕ) :
    r102CubeBathSlice s u q=u (s,q) := rfl

variable [Fintype S]

@[simp] theorem r102_cube_bath_assemble_at (u : S→R102BathSector J) (p : (S×(J→ℕ))) :
    r102CubeBathAssemble u p=u p.1 p.2 := rfl

@[simp] theorem r102_cube_bath_slice_assemble (s : S) (u : S→R102BathSector J) :
    r102CubeBathSlice s (r102CubeBathAssemble u)=u s :=
  lp.ext (funext fun _=>rfl)

omit [Fintype S] in
theorem r102_cube_bath_ext {u v : R102BlockBath S J}
    (h : ∀ s,r102CubeBathSlice s u=r102CubeBathSlice s v) : u=v := by
  apply lp.ext
  funext p
  exact congrArg (fun a : R102BathSector J=>a p.2) (h p.1)

theorem r102_cube_bath_norm_sq (u : R102BlockBath S J) :
    ‖u‖^2=∑ s : S,‖r102CubeBathSlice s u‖^2 := by
  simp only [r102_scalar_lp_norm_sq,r102_cube_bath_slice_at]
  rw [(r102_scalar_lp_summable u).tsum_prod,tsum_fintype]

omit [Fintype S] in
@[simp] theorem r102_cube_bath_slice_add (s : S) (u v : R102BlockBath S J) :
    r102CubeBathSlice s (u+v)=r102CubeBathSlice s u+r102CubeBathSlice s v :=
  lp.ext (funext fun _=>rfl)

omit [Fintype S] in
@[simp] theorem r102_cube_bath_slice_smul (s : S) (c : ℝ) (u : R102BlockBath S J) :
    r102CubeBathSlice s (c • u)=c • r102CubeBathSlice s u :=
  lp.ext (funext fun _=>rfl)

/-- Put a bath vector in a specified true spin sector (zero in the other
spin sectors). This is not a finite truncation of oscillator levels. -/
def r102CubeBathSection (s : S) (u : R102BathSector J) : R102BlockBath S J :=
  r102CubeBathAssemble (fun r=>if r=s then u else 0)

@[simp] theorem r102_cube_bath_section_slice (s r : S) (u : R102BathSector J) :
    r102CubeBathSlice r (r102CubeBathSection s u)=if r=s then u else 0 :=
  r102_cube_bath_slice_assemble _ _

@[simp] theorem r102_cube_bath_section_at (s : S) (u : R102BathSector J)
    (p : (S×(J→ℕ))) :
    r102CubeBathSection s u p=if p.1=s then u p.2 else 0 := by
  rw [r102CubeBathSection,r102_cube_bath_assemble_at]
  split <;> rfl

theorem r102_cube_bath_section_delta [DecidableEq S] [DecidableEq (J→ℕ)]
    (s : S) (q : J→ℕ) :
    r102CubeBathSection s (lp.single 2 q 1) = lp.single 2 (s,q) 1 := by
  apply lp.ext
  funext p
  rw [r102_cube_bath_section_at]
  rcases p with ⟨r,k⟩
  by_cases h : r=s
  · subst r
    rw [if_pos rfl]
    by_cases e : k=q
    · subst k
      simp only [lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ e,lp.single_apply_ne]
      exact fun h=>e (congrArg Prod.snd h)
  · rw [if_neg h,lp.single_apply_ne]
    exact fun e=>h (congrArg Prod.fst e)

/-- Orthogonal direct sum of the (possibly different) exact bath
isometries for each physical spin block. -/
def r102CubeBathBlockEquiv (W : S→R102BathSector J ≃ₗᵢ[ℝ] R102BathSector J) :
    R102BlockBath S J ≃ₗᵢ[ℝ] R102BlockBath S J where
  toFun u := r102CubeBathAssemble (fun s=>W s (r102CubeBathSlice s u))
  invFun u := r102CubeBathAssemble (fun s=>(W s).symm (r102CubeBathSlice s u))
  left_inv u := by
    apply r102_cube_bath_ext
    intro s
    simp only [r102_cube_bath_slice_assemble,LinearIsometryEquiv.symm_apply_apply]
  right_inv u := by
    apply r102_cube_bath_ext
    intro s
    simp only [r102_cube_bath_slice_assemble,LinearIsometryEquiv.apply_symm_apply]
  map_add' u v := by
    apply r102_cube_bath_ext
    intro s
    simp only [r102_cube_bath_slice_assemble,r102_cube_bath_slice_add,map_add]
  map_smul' c u := by
    apply r102_cube_bath_ext
    intro s
    simp only [r102_cube_bath_slice_assemble,r102_cube_bath_slice_smul,map_smul,RingHom.id_apply]
  norm_map' u := by
    have h : ‖r102CubeBathAssemble (fun s=>W s (r102CubeBathSlice s u))‖^2=‖u‖^2 := by
      rw [r102_cube_bath_norm_sq,r102_cube_bath_norm_sq]
      simp only [r102_cube_bath_slice_assemble,LinearIsometryEquiv.norm_map]
    exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.le)
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.ge)

theorem r102_cube_bath_block_equiv_slice
    (W : S→R102BathSector J ≃ₗᵢ[ℝ] R102BathSector J)
    (s : S) (u : R102BlockBath S J) :
    r102CubeBathSlice s (r102CubeBathBlockEquiv W u) = W s (r102CubeBathSlice s u) := by
  change r102CubeBathSlice s (r102CubeBathAssemble (fun r=>W r (r102CubeBathSlice r u)))=_
  exact r102_cube_bath_slice_assemble s _

theorem r102_cube_bath_block_equiv_section
    (W : S→R102BathSector J ≃ₗᵢ[ℝ] R102BathSector J)
    (s : S) (u : R102BathSector J) :
    r102CubeBathBlockEquiv W (r102CubeBathSection s u) = r102CubeBathSection s (W s u) := by
  apply r102_cube_bath_ext
  intro r
  rw [r102_cube_bath_block_equiv_slice,r102_cube_bath_section_slice,r102_cube_bath_section_slice]
  by_cases h : r=s
  · subst r
    simp only [if_true]
  · simp only [if_neg h,map_zero]

#print axioms r102_cube_bath_norm_sq
#print axioms r102_cube_bath_section_delta
#print axioms r102CubeBathBlockEquiv
#print axioms r102_cube_bath_block_equiv_section
end SK.PhysicalRenewal.Mehl
