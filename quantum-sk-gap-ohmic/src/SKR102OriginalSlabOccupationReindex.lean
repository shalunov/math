module

public import SKR102OriginalGenericSelectionFromPartition
public import Mathlib.Basic.Denumerable

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Micro WardSpectral
open scoped Topology ENNReal InnerProductSpace lp Classical
namespace SK
open PhysicalRenewal.Mehl

def occPermuteVector {A B : Type*} (e : A≃B) (u : ℓ²(A,ℝ)) : ℓ²(B,ℝ) :=
  ⟨fun b=>u (e.symm b),memℓp_gen <|
    ((memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mp (lp.memℓp u)).comp_injective
      e.symm.injective⟩

theorem occ_permute_norm {A B : Type*} (e : A≃B) (u : ℓ²(A,ℝ)) :
    ‖occPermuteVector e u‖=‖u‖ := by
  have hp : 0 < (2:ℝ≥0∞).toReal := by norm_num
  have hs : ‖occPermuteVector e u‖ ^ (2:ℝ≥0∞).toReal=‖u‖ ^ (2:ℝ≥0∞).toReal := by
    rw [lp.norm_rpow_eq_tsum hp,lp.norm_rpow_eq_tsum hp]
    exact e.symm.tsum_eq (fun a=>‖u a‖^(2:ℝ≥0∞).toReal)
  exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp.ne').mp hs

def occPermute {A B : Type*} (e : A≃B) : ℓ²(A,ℝ) ≃ₗᵢ[ℝ] ℓ²(B,ℝ) where
  toFun := occPermuteVector e
  invFun := occPermuteVector e.symm
  left_inv u := lp.ext (funext fun a=>congrArg u (e.symm_apply_apply a))
  right_inv u := lp.ext (funext fun b=>congrArg u (e.apply_symm_apply b))
  map_add' _ _ := lp.ext (funext fun _=>rfl)
  map_smul' _ _ := lp.ext (funext fun _=>rfl)
  norm_map' := occ_permute_norm e

def occBasis {A B : Type*} (e : A≃B) (b : HilbertBasis A ℝ ℓ²(A,ℝ)) :
    HilbertBasis B ℝ ℓ²(B,ℝ) :=
  HilbertBasis.ofRepr ((occPermute e).symm.trans (b.repr.trans (occPermute e)))

private theorem occ_basis_repr {A B : Type*} (e : A≃B) (b : HilbertBasis A ℝ ℓ²(A,ℝ))
    (u : ℓ²(A,ℝ)) (p : B) :
    (occBasis e b).repr (occPermute e u) p=b.repr u (e.symm p) := by
  change b.repr ((occPermute e).symm (occPermute e u)) (e.symm p)=_
  rw [LinearIsometryEquiv.symm_apply_apply]

private theorem occ_heat_conj {A B : Type*} (e : A≃B) (b : HilbertBasis A ℝ ℓ²(A,ℝ))
    (ell : A→ℝ) {C t : ℝ} (hl : ∀ p,-C≤ell p) (ht : 0≤t) (u : ℓ²(A,ℝ)) :
    realSpectralHeat (occBasis e b) (ell ∘ e.symm) (fun p=>hl (e.symm p)) ht
      (occPermute e u)=occPermute e (realSpectralHeat b ell hl ht u) := by
  apply (occBasis e b).repr.injective
  apply lp.ext
  funext p
  rw [realSpectralHeat_repr,occ_basis_repr,occ_basis_repr,realSpectralHeat_repr]
  rfl

private theorem occ_permute_common {n : ℕ} {J L : Type*}
    (e : R102SpinOccupation n J≃R102SpinOccupation n L) (p : R102SpinOccupation n J) :
    occPermute e (r102CommonSpinOccupationBasis p)=r102CommonSpinOccupationBasis (e p) := by
  rw [r102_common_spin_occupation_basis_at,r102_common_spin_occupation_basis_at]
  apply lp.ext
  funext q
  change (lp.single (E:=fun _ : R102SpinOccupation n J=>ℝ) 2 p (1:ℝ)) (e.symm q)=
    (lp.single (E:=fun _ : R102SpinOccupation n L=>ℝ) 2 (e p) (1:ℝ)) q
  by_cases h : q=e p
  · subst q
    rw [e.symm_apply_apply,lp.single_apply_self,lp.single_apply_self]
  · have hn : e.symm q≠p := fun v=>h (by simpa using congrArg e v)
    rw [lp.single_apply_ne _ _ _ hn,lp.single_apply_ne _ _ _ h]

set_option maxHeartbeats 1000000 in
/-- The same full spin-bath spectral frames reindexed by an occupation
bijection. This does not remove any oscillator, change an energy, or
substitute a finite occupation cutoff for the original physical space. -/
def R102OriginalSlabFrames.reindexOccupation {n : ℕ} {J L : Type*} {β b : ℝ}
    (s : R102OriginalSlabFrames n J β b) (e : R102SpinOccupation n J≃R102SpinOccupation n L) :
    R102OriginalSlabFrames n L β b where
  left := occBasis e s.left
  right := occBasis e s.right
  eLeft := s.eLeft ∘ e.symm
  eRight := s.eRight ∘ e.symm
  CLeft := s.CLeft
  CRight := s.CRight
  boundLeft p := s.boundLeft (e.symm p)
  boundRight p := s.boundRight (e.symm p)
  sumLeft := (e.symm.summable_iff (f:=r102SlabEigenWeight s.eLeft β)).mpr s.sumLeft
  sumRight := (e.symm.summable_iff (f:=r102SlabEigenWeight s.eRight β)).mpr s.sumRight
  posLeft := by
    change 0<∑' p,r102SlabEigenWeight s.eLeft β (e.symm p)
    rw [e.symm.tsum_eq]
    exact s.posLeft
  posRight := by
    change 0<∑' p,r102SlabEigenWeight s.eRight β (e.symm p)
    rw [e.symm.tsum_eq]
    exact s.posRight
  doubleLeft := (e.symm.summable_iff (f:=r102SlabEigenWeight s.eLeft (β*b+β*b))).mpr s.doubleLeft
  doubleRight := (e.symm.summable_iff (f:=r102SlabEigenWeight s.eRight ((β-β*b)+(β-β*b)))).mpr s.doubleRight

theorem r102_original_slab_reindex_left {n : ℕ} {J L : Type*} {β b : ℝ}
    (s : R102OriginalSlabFrames n J β b) (e : R102SpinOccupation n J≃R102SpinOccupation n L) :
    (s.reindexOccupation e).leftPartition=s.leftPartition := by
  change (∑' p,r102SlabEigenWeight s.eLeft β (e.symm p))=∑' p,r102SlabEigenWeight s.eLeft β p
  exact e.symm.tsum_eq (r102SlabEigenWeight s.eLeft β)

theorem r102_original_slab_reindex_right {n : ℕ} {J L : Type*} {β b : ℝ}
    (s : R102OriginalSlabFrames n J β b) (e : R102SpinOccupation n J≃R102SpinOccupation n L) :
    (s.reindexOccupation e).rightPartition=s.rightPartition := by
  change (∑' p,r102SlabEigenWeight s.eRight β (e.symm p))=∑' p,r102SlabEigenWeight s.eRight β p
  exact e.symm.tsum_eq (r102SlabEigenWeight s.eRight β)

theorem r102_original_slab_reindex_ordered {n : ℕ} {J L : Type*} {β b : ℝ}
    (s : R102OriginalSlabFrames n J β b) (e : R102SpinOccupation n J≃R102SpinOccupation n L)
    (hb : 0<β) (h : b∈Icc (0:ℝ) 1) :
    (s.reindexOccupation e).orderedTrace hb h=s.orderedTrace hb h := by
  let τ := (r102_slab_clock_normalization hb h).1
  let c := r102CommonSpinOccupationBasis (n:=n) (J:=J)
  let d := r102CommonSpinOccupationBasis (n:=n) (J:=L)
  let A := realSpectralHeat s.left s.eLeft s.boundLeft τ.1
  let B := realSpectralHeat s.right s.eRight s.boundRight (sub_nonneg.mpr τ.2)
  let A' := realSpectralHeat (occBasis e s.left) (s.eLeft ∘ e.symm)
    (fun p=>s.boundLeft (e.symm p)) τ.1
  let B' := realSpectralHeat (occBasis e s.right) (s.eRight ∘ e.symm)
    (fun p=>s.boundRight (e.symm p)) (sub_nonneg.mpr τ.2)
  change (∑' q,inner ℝ (d q) (A' (B' (d q))))=∑' p,inner ℝ (c p) (A (B (c p)))
  rw [←e.tsum_eq (fun q=>inner ℝ (d q) (A' (B' (d q))))]
  refine tsum_congr fun p=>?_
  change inner ℝ (d (e p)) (A' (B' (d (e p))))=_
  rw [←occ_permute_common e p]
  have ha := occ_heat_conj e s.left s.eLeft s.boundLeft τ.1 (B (c p))
  have hb' := occ_heat_conj e s.right s.eRight s.boundRight (sub_nonneg.mpr τ.2) (c p)
  change A' (occPermute e (B (c p)))=_ at ha
  change B' (occPermute e (c p))=_ at hb'
  rw [hb',ha,(occPermute e).inner_map_map]

/-- Whole occupation sets are countably infinite for a finite nonempty
bath, so they can be presented in the fixed index type needed by the
existing outer binder. This is an index transport, not an equivalence
of different physical oscillator Hamiltonians. -/
def r102_original_finite_bath_occupation_equiv_unit (n : ℕ) (J : Type*) [Finite J] [Nonempty J] :
    R102SpinOccupation n J ≃ R102SpinOccupation n Unit :=
  Equiv.prodCongr (Equiv.refl _)
    (nonempty_equiv_of_countable.some : (J→ℕ) ≃ (Unit→ℕ))

theorem r102_original_slab_partition_identity_reindex {n : ℕ} {J L : Type*} {Γ β b : ℝ}
    (hb : 0<β) (h : b∈Icc (0:ℝ) 1) (B : Kern) (a w ε : ℝ) (g : Sample n)
    (s : R102OriginalSlabFrames n J β b) (e : R102SpinOccupation n J≃R102SpinOccupation n L)
    (cert : R102OriginalFiniteSlabPartitionIdentity (Γ:=Γ) hb h B a w ε g s) :
    R102OriginalFiniteSlabPartitionIdentity (Γ:=Γ) hb h B a w ε g (s.reindexOccupation e) := by
  obtain ⟨C,hC,hm,hl,hr⟩ := cert
  exact ⟨C,hC,(r102_original_slab_reindex_ordered s e hb h).trans hm,
    (r102_original_slab_reindex_left s e).trans hl,(r102_original_slab_reindex_right s e).trans hr⟩

#print axioms r102_original_slab_reindex_ordered
#print axioms r102_original_slab_partition_identity_reindex
end SK
