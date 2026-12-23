module
public import JointGroupsRationalMarkedKernelExact
public import JointGroupsSortedAddNormalizeExact
public import Mathlib.LinearAlgebra.Multilinear.Basic

@[expose] public section
open scoped Cardinal DirectSum Classical BigOperators
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def rationalFinsuppProduct {I : Type u} {n : ℕ} (i₀ : Fin n) (v : Fin n → I →₀ ℚ) : I →₀ ℚ :=
  Finsupp.onFinset (v i₀).support (fun j => ∏ i, v i j)
    (fun _j h => Finsupp.mem_support_iff.mpr (fun hz => h (Finset.prod_eq_zero (Finset.mem_univ i₀) hz)))

theorem rationalFinsuppProduct_apply {I : Type u} {n : ℕ} (i₀ : Fin n) (v : Fin n → I →₀ ℚ) (j : I) :
    rationalFinsuppProduct i₀ v j = ∏ i, v i j := rfl

def rationalFinsuppProduct_linear {I : Type u} {n : ℕ} (i₀ : Fin n) :
    MultilinearMap ℤ (fun _ : Fin n => I →₀ ℚ) (I →₀ ℚ) := by
  refine ⟨rationalFinsuppProduct i₀,?_ ,?_⟩
  · intro hd v i x y
    ext1 j
    let G := (MultilinearMap.mkPiAlgebra ℤ (Fin n) ℚ).compLinearMap
      (fun _ => (Finsupp.lapply j : (I →₀ ℚ) →ₗ[ℤ] ℚ))
    exact G.map_update_add v i x y
  · intro hd v i c x
    ext1 j
    let G := (MultilinearMap.mkPiAlgebra ℤ (Fin n) ℚ).compLinearMap
      (fun _ => (Finsupp.lapply j : (I →₀ ℚ) →ₗ[ℤ] ℚ))
    exact G.map_update_smul v i c x

theorem rationalFinsuppProduct_single {I : Type u} {n : ℕ} (i₀ : Fin n) (j : I) (v : Fin n → ℚ) :
    rationalFinsuppProduct i₀ (fun i => Finsupp.single j (v i)) =
      Finsupp.single j (∏ i, v i) := by
  ext1 t
  unfold rationalFinsuppProduct
  rw [Finsupp.onFinset_apply]
  by_cases h : t = j
  · subst t
    simp only [Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Finsupp.single_eq_of_ne h)

variable {I : Type u} (K : I → AddSubgroup ℚ)

def wholeMarkedKernel : AddSubgroup (I →₀ ℚ) where
  carrier := {v | ∀ j, v j ∈ K j}
  zero_mem' j := by simpa only [Finsupp.zero_apply] using (K j).zero_mem
  add_mem' h₁ h₂ j := (K j).add_mem (h₁ j) (h₂ j)
  neg_mem' h j := (K j).neg_mem (h j)

abbrev MarkedKernelOutput := (I →₀ ℚ) ⧸ wholeMarkedKernel K
abbrev MarkedKernelGroup := (I →₀ ℚ) × MarkedKernelOutput K

def markedKernelMap : (I →₀ ℚ) →+ MarkedKernelOutput K :=
  QuotientAddGroup.mk' (wholeMarkedKernel K)

theorem markedKernel_single_zero (j : I) (q : ℚ) :
    markedKernelMap K (Finsupp.single j q) = 0 ↔ q ∈ K j := by
  change ((Finsupp.single j q : I →₀ ℚ) : MarkedKernelOutput K) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  refine ⟨fun h => ?_,fun h k => ?_⟩
  · simpa only [Finsupp.single_eq_same] using h j
  · by_cases hk : k = j
    · subst k
      simpa only [Finsupp.single_eq_same]
    · simpa only [Finsupp.single_eq_of_ne hk] using (K k).zero_mem

theorem markedRational_group_card {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hI : Cardinal.mk I ≤ a) :
    Cardinal.mk (MarkedKernelGroup K) ≤ a := by
  have hQ : Cardinal.lift.{u} (Cardinal.mk ℚ) ≤ a := by
    exact ((Cardinal.lift_le.mpr (Cardinal.mk_le_aleph0 (α:=ℚ))).trans_eq Cardinal.lift_aleph0).trans ha
  have hP : Cardinal.mk (I × ℚ) ≤ a := by
    rw [Cardinal.mk_prod,Cardinal.lift_uzero]
    exact (mul_le_mul' hI hQ).trans_eq (Cardinal.mul_eq_self ha)
  let e := toOrdinalSlots hP
  let : Infinite a.ord.ToType := Cardinal.infinite_iff.mpr ((Cardinal.mk_ord_toType a).symm ▸ ha)
  have hF : Cardinal.mk (I →₀ ℚ) ≤ a := calc
    _ ≤ Cardinal.mk (Finset (I × ℚ)) := Cardinal.mk_le_of_injective (Finsupp.graph_injective I ℚ)
    _ ≤ Cardinal.mk (Finset a.ord.ToType) := Cardinal.mk_le_of_injective (Finset.map_injective e)
    _ = a := (Cardinal.mk_finset_of_infinite _).trans (Cardinal.mk_ord_toType a)
  have hD : Cardinal.mk (MarkedKernelOutput K) ≤ a :=
    (Cardinal.mk_le_of_surjective (QuotientAddGroup.mk'_surjective (wholeMarkedKernel K))).trans hF
  exact IU.Root.Packing.slot_card_pair ha hF hD

def markedKernelMultilinear {n : ℕ} (i₀ : Fin n) :
    MultilinearMap ℤ (fun _ : Fin n => MarkedKernelGroup K) (MarkedKernelGroup K) :=
  ((LinearMap.inr ℤ (I →₀ ℚ) (MarkedKernelOutput K)).comp (markedKernelMap K).toIntLinearMap).compMultilinearMap
    ((rationalFinsuppProduct_linear i₀).compLinearMap (fun _ => LinearMap.fst ℤ _ _))

def markedKernelInput (j : I) (q : ℚ) : MarkedKernelGroup K := (Finsupp.single j q,0)

theorem markedKernelMultilinear_at {n : ℕ} (i₀ : Fin n) (j : I) (v : Fin n → ℚ) :
    markedKernelMultilinear K i₀ (fun i => markedKernelInput K j (v i)) =
      (0,markedKernelMap K (Finsupp.single j (∏ i, v i))) := by
  change (0,markedKernelMap K (rationalFinsuppProduct i₀ (fun i => Finsupp.single j (v i)))) = _
  rw [rationalFinsuppProduct_single]

theorem markedKernelInput_mul (j : I) (m : ℕ) (q : ℚ) :
    m • markedKernelInput K j q = markedKernelInput K j (m • q) := by
  exact Prod.ext (map_nsmul (Finsupp.singleAddHom j) m q).symm (nsmul_zero _)

#print axioms markedKernelMultilinear_at
end
end IU.Root.Ch17.JointGroups
