import IU1581PureFiniteIntegerSystemLiteralCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.Tactic.DSimpPercent
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Algebra.Module.ULift
import Mathlib.Data.Fintype.Card

set_option autoImplicit false


section

open scoped TensorProduct BigOperators

noncomputable section

namespace InvariantsUniversality.LastLayer1581.LocalPhysicalTensor

/-!
This private dependency slice attributes the finite-sum proof to Mathlib's
TensorProduct/Finiteness (Jz Pan, Apache-2.0) and one-slot complement equivalence
to PiTensorProduct/Generators (Joël Riou, Apache-2.0), pinned at
56a005855ea17e0b0958f73ec801ae140b0a1679. The declarations are here under a
different project namespace. The local right-tensor kernel proof below follows
the quotient-lift proof in RightExactness (Antoine Chambert-Loir, Apache-2.0),
but only needs the actual kernel of the single surjection, not codomain algebra
or ideals.
-/

section FiniteWords

variable {R M N : Type*}
variable [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]

/-- For any element `x` of `M ⊗[R] N`, there exists a finite subset `{ (m_i, n_i) }`
of `M × N` such that each `m_i` is distinct (we represent it as an element of `M →₀ N`),
such that `x` is equal to the sum of `m_i ⊗ₜ[R] n_i`. -/
theorem exists_finsupp_left (x : M ⊗[R] N) :
    ∃ S : M →₀ N, x = S.sum fun m n ↦ m ⊗ₜ[R] n := by
  induction x with
  | tmul x y => exact ⟨Finsupp.single x y, by simp⟩
  | add x y hx hy =>
    obtain ⟨Sx, hx⟩ := hx
    obtain ⟨Sy, hy⟩ := hy
    use Sx + Sy
    rw [hx, hy]
    exact (Finsupp.sum_add_index' (by simp) TensorProduct.tmul_add).symm
theorem exists_finset (x : M ⊗[R] N) :
    ∃ S : Finset (M × N), x = S.sum fun i ↦ i.1 ⊗ₜ[R] i.2 := by
  obtain ⟨S, h⟩ := exists_finsupp_left x
  use S.graph
  rw [h, Finsupp.sum]
  apply Finset.sum_nbij' (fun m ↦ ⟨m, S m⟩) Prod.fst <;> simp

end FiniteWords

section SingleSlot

open PiTensorProduct

variable (R : Type*) {ι : Type*} [DecidableEq ι] (M : ι → Type*)
  [CommSemiring R] [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

noncomputable def equivPiTensorComplSingletonTensor (i₀ : ι) :
    (⨂[R] i, M i) ≃ₗ[R] ((⨂[R] (i : ({i₀}ᶜ : Set ι)), M i) ⊗[R] M i₀) :=
  (reindex R (s := M) (Equiv.subtypeNeSumPUnit.{0} i₀).symm).trans
    ((tmulEquivDep R (fun i ↦ M (Equiv.subtypeNeSumPUnit i₀ i))).symm.trans
      (LinearEquiv.lTensor _ (subsingletonEquiv Unit.unit)))

set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma equivPiTensorComplSingletonTensor_tprod (i₀ : ι) (m : ∀ i, M i) :
    equivPiTensorComplSingletonTensor R M i₀ (⨂ₜ[R] i, m i) =
      (⨂ₜ[R] (j : ((Set.singleton i₀)ᶜ : Set ι)), m j) ⊗ₜ m i₀:= by
  dsimp [equivPiTensorComplSingletonTensor]
  have : (reindex R M (Equiv.subtypeNeSumPUnit.{0} i₀).symm) (⨂ₜ[R] (i : ι), m i) =
      ⨂ₜ[R] j, m ((Equiv.subtypeNeSumPUnit.{0} i₀) j) := by
    simp_rw [reindex_tprod (R := R) (s := M), Equiv.symm_symm]
  rw [dsimp% this, dsimp% tmulEquivDep_symm_apply R
    (fun i ↦ M ((Equiv.subtypeNeSumPUnit.{0} i₀) i))]
  exact (LinearEquiv.lTensor_tmul _ _ _ _).trans (by congr; simp)

end SingleSlot

section RightTensorKernel

variable {N P Q : Type*} [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
variable (g : N →ₗ[ℤ] P)

private abbrev tensorKernelRange : Submodule ℤ (N ⊗[ℤ] Q) :=
  LinearMap.range ((LinearMap.ker g).subtype.rTensor Q)

private theorem kernelTensor_mem_range {x : N} (hx : g x = 0) (q : Q) :
    x ⊗ₜ[ℤ] q ∈ tensorKernelRange (Q:=Q) g :=
  ⟨(⟨x,LinearMap.mem_ker.mpr hx⟩ : LinearMap.ker g) ⊗ₜ[ℤ] q,rfl⟩

private def quotientTensorReader {s : P → N} (hs : Function.RightInverse s g) :
    (P ⊗[ℤ] Q) →ₗ[ℤ] ((N ⊗[ℤ] Q) ⧸ tensorKernelRange (Q:=Q) g) :=
  TensorProduct.lift {
    toFun := fun p => (tensorKernelRange (Q:=Q) g).mkQ.comp (TensorProduct.mk ℤ N Q (s p))
    map_add' := fun p p' => LinearMap.ext fun q => (Submodule.Quotient.eq _).mpr <| by
      change s (p + p') ⊗ₜ[ℤ] q - (s p ⊗ₜ[ℤ] q + s p' ⊗ₜ[ℤ] q) ∈ tensorKernelRange g
      rw [← TensorProduct.add_tmul, ← TensorProduct.sub_tmul]
      apply kernelTensor_mem_range g _ q
      rw [map_sub,map_add,hs (p+p'),hs p,hs p',sub_self]
    map_smul' := fun c p => LinearMap.ext fun q => (Submodule.Quotient.eq _).mpr <| by
      change s (c • p) ⊗ₜ[ℤ] q - c • (s p ⊗ₜ[ℤ] q) ∈ tensorKernelRange g
      rw [TensorProduct.smul_tmul', ← TensorProduct.sub_tmul]
      apply kernelTensor_mem_range g _ q
      rw [map_sub,map_smul,hs (c • p),hs p,sub_self] }

private theorem quotientTensorReader_comp {s : P → N} (hs : Function.RightInverse s g) :
    (quotientTensorReader (Q:=Q) g hs).comp (g.rTensor Q) = (tensorKernelRange (Q:=Q) g).mkQ := by
  apply TensorProduct.ext'
  intro n q
  change ((Submodule.Quotient.mk (p:=tensorKernelRange (Q:=Q) g) (s (g n) ⊗ₜ[ℤ] q))) =
    Submodule.Quotient.mk (n ⊗ₜ[ℤ] q)
  apply (Submodule.Quotient.eq _).mpr
  rw [← TensorProduct.sub_tmul]
  apply kernelTensor_mem_range g _ q
  rw [map_sub,hs (g n),sub_self]

theorem rightTensor_kernel_of_surjective (hg : Function.Surjective g) :
    LinearMap.ker (g.rTensor Q) = LinearMap.range ((LinearMap.ker g).subtype.rTensor Q) := by
  let s := Function.surjInv hg
  have hs : Function.RightInverse s g := Function.rightInverse_surjInv hg
  ext z
  constructor
  · intro hz
    have h := congrArg (quotientTensorReader (Q:=Q) g hs) (LinearMap.mem_ker.mp hz)
    rw [map_zero] at h
    change ((quotientTensorReader (Q:=Q) g hs).comp (g.rTensor Q)) z = 0 at h
    rw [quotientTensorReader_comp g hs] at h
    exact (Submodule.Quotient.mk_eq_zero (p:=tensorKernelRange (Q:=Q) g)).mp h
  · rintro ⟨z,rfl⟩
    apply LinearMap.mem_ker.mpr
    change ((g.rTensor Q).comp ((LinearMap.ker g).subtype.rTensor Q)) z = 0
    rw [← LinearMap.rTensor_comp,LinearMap.comp_ker_subtype,LinearMap.rTensor_zero,
      LinearMap.zero_apply]

end RightTensorKernel


end InvariantsUniversality.LastLayer1581.LocalPhysicalTensor
end
end

section

open scoped TensorProduct BigOperators

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root.Ch17.JointGroups

universe u v w

section FiniteRelations

variable {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]

/-- The actual checked finite integer-systems definition, reindexed by arbitrary genuine finite
row and witness types. No tensor preservation property is an input. -/
theorem exists_solve_finite_of_pure (e : A →ₗ[ℤ] B)
    (he : PureAddEmbedding e.toAddMonoidHom) {I J : Type*} [Fintype I] [Fintype J]
    (M : I → J → ℤ) (c : I → A) (y : J → B)
    (hy : ∀ i, (∑ j, M i j • y j) = e (c i)) :
    ∃ x : J → A, ∀ i, (∑ j, M i j • x j) = c i := by
  let iFin := Fintype.equivFin I
  let jFin := Fintype.equivFin J
  let M' : IntegerSystem (Fintype.card I) (Fintype.card J) :=
    fun i j => M (iFin.symm i) (jFin.symm j)
  have hy' : M'.Solves B (e.toAddMonoidHom ∘ c ∘ iFin.symm) (y ∘ jFin.symm) := by
    intro i
    change (∑ j : Fin (Fintype.card J), M (iFin.symm i) (jFin.symm j) • y (jFin.symm j)) =
      e (c (iFin.symm i))
    rw [jFin.symm.sum_comp (fun j => M (iFin.symm i) j • y j)]
    exact hy (iFin.symm i)
  obtain ⟨x,hx⟩ := he.2 _ _ M' (c ∘ iFin.symm) ⟨y ∘ jFin.symm,hy'⟩
  refine ⟨x ∘ jFin,fun i => ?_⟩
  have hi := hx (iFin i)
  change (∑ j : Fin (Fintype.card J), M (iFin.symm (iFin i)) (jFin.symm j) • x j) =
    c (iFin.symm (iFin i)) at hi
  rw [Equiv.symm_apply_apply] at hi
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
    (jFin.sum_comp (fun j => M i (jFin.symm j) • x j)).trans hi

end FiniteRelations

section TensorPurity

variable {A : Type u} {B : Type v} {D : Type w}
variable [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]

/-- Tensoring the actual printed notion of purity with an arbitrary integral group preserves
injectivity. Free-presentation right exactness produces finitely many kernel words; solving
their coefficient equations uses exactly the earlier checked finite-system notion of purity. -/
theorem pure_lTensor_injective (e : A →ₗ[ℤ] B) (he : PureAddEmbedding e.toAddMonoidHom) :
    Function.Injective (e.lTensor D) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨s,rfl⟩ := LocalPhysicalTensor.exists_finset z
  let F : (D →₀ ℤ) →ₗ[ℤ] D := Finsupp.linearCombination ℤ id
  have hF_single (d : D) : F (Finsupp.single d 1) = d := by
    simp [F]
  have hF_surj : Function.Surjective F := fun d => ⟨Finsupp.single d 1,hF_single d⟩
  let P := LinearMap.ker F
  have hB := LocalPhysicalTensor.rightTensor_kernel_of_surjective (Q:=B) F hF_surj
  have hA := LocalPhysicalTensor.rightTensor_kernel_of_surjective (Q:=A) F hF_surj
  let b : (D →₀ ℤ) ⊗[ℤ] B := ∑ z ∈ s, Finsupp.single z.1 1 ⊗ₜ[ℤ] e z.2
  have hb : F.rTensor B b = 0 := by
    change (F.rTensor B) (∑ z ∈ s, Finsupp.single z.1 1 ⊗ₜ[ℤ] e z.2) = 0
    simpa only [map_sum, LinearMap.rTensor_tmul, hF_single, LinearMap.lTensor_tmul] using hz
  have hb' : b ∈ LinearMap.range (P.subtype.rTensor B) := by
    rw [← hB]
    exact LinearMap.mem_ker.mpr hb
  obtain ⟨k,hk⟩ := hb'
  obtain ⟨w,rfl⟩ := LocalPhysicalTensor.exists_finset k
  let t : Finset D := (s.image Prod.fst) ∪ w.biUnion (fun w => w.1.val.support)
  let c : D → A := fun i => ∑ z ∈ s, (Finsupp.single z.1 (1 : ℤ)) i • z.2
  have hc (i : D) :
      (∑ j : w, (j.val.1.val : D →₀ ℤ) i • j.val.2) = e (c i) := by
    have H := congrArg (fun x => TensorProduct.finsuppScalarLeft ℤ B D x i) hk
    change TensorProduct.finsuppScalarLeft ℤ B D
      ((P.subtype.rTensor B) (∑ j ∈ w, j.1 ⊗ₜ[ℤ] j.2)) i =
      TensorProduct.finsuppScalarLeft ℤ B D
        (∑ z ∈ s, Finsupp.single z.1 1 ⊗ₜ[ℤ] e z.2) i at H
    calc
      (∑ j : w, (j.val.1.val : D →₀ ℤ) i • j.val.2) =
          ∑ j ∈ w, (j.1.val : D →₀ ℤ) i • j.2 :=
        Finset.sum_coe_sort w (fun j : P × B => (j.1.val : D →₀ ℤ) i • j.2)
      _ = e (c i) := by
        simpa only [c, map_sum, map_smul, Finsupp.finsetSum_apply, LinearMap.rTensor_tmul,
          Submodule.coe_subtype, TensorProduct.finsuppScalarLeft_apply_tmul_apply] using H
  obtain ⟨x,hx⟩ := exists_solve_finite_of_pure e he
    (fun i : t => fun j : w => (j.val.1.val : D →₀ ℤ) i.val)
    (fun i : t => c i.val) (fun j : w => j.val.2) (fun i => hc i.val)
  have hx' (i : D) : (∑ j : w, (j.val.1.val : D →₀ ℤ) i • x j) = c i := by
    by_cases hi : i ∈ t
    · exact hx ⟨i,hi⟩
    · have h1 (j : w) : (j.val.1.val : D →₀ ℤ) i = 0 := by
        apply Finsupp.notMem_support_iff.mp
        intro hij
        exact hi (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j.val,j.property,hij⟩))
      have h2 (z : D × A) (hzs : z ∈ s) : i ≠ z.1 := by
        intro H
        exact hi (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z,hzs,H.symm⟩))
      have h3 : c i = 0 := by
        change (∑ z ∈ s, (Finsupp.single z.1 (1 : ℤ)) i • z.2) = 0
        apply Finset.sum_eq_zero
        intro z hzs
        rw [Finsupp.single_eq_of_ne (h2 z hzs),zero_smul]
      simp only [h1, zero_smul, Finset.sum_const_zero, h3]
  let a : (D →₀ ℤ) ⊗[ℤ] A := ∑ z ∈ s, Finsupp.single z.1 1 ⊗ₜ[ℤ] z.2
  have ha : (P.subtype.rTensor A) (∑ j : w, j.val.1 ⊗ₜ[ℤ] x j) = a := by
    apply (TensorProduct.finsuppScalarLeft ℤ A D).injective
    ext i
    simp only [a, map_sum, Finsupp.finsetSum_apply, LinearMap.rTensor_tmul, Submodule.coe_subtype,
      TensorProduct.finsuppScalarLeft_apply_tmul_apply]
    exact hx' i
  have hfa : F.rTensor A a = 0 :=
    LinearMap.mem_ker.mp (hA.symm ▸ (show a ∈ LinearMap.range (P.subtype.rTensor A)
      from ⟨_,ha⟩))
  simpa only [a,map_sum,LinearMap.rTensor_tmul,hF_single] using hfa

theorem pure_rTensor_injective (e : A →ₗ[ℤ] B) (he : PureAddEmbedding e.toAddMonoidHom) :
    Function.Injective (e.rTensor D) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have hd : e.lTensor D (TensorProduct.comm ℤ A D z) = 0 := by
    rw [LinearMap.lTensor_comm, hz, map_zero]
  have ht : TensorProduct.comm ℤ A D z = 0 :=
    (injective_iff_map_eq_zero _).mp (pure_lTensor_injective e he) _ hd
  exact (TensorProduct.comm ℤ A D).injective (ht.trans (map_zero _).symm)

end TensorPurity


end InvariantsUniversality.LastLayer1581
end
end

section

open scoped TensorProduct

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root.Ch17.JointGroups

universe u v

section TensorStable

variable {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def TensorMonic (f : A →ₗ[ℤ] B) : Prop :=
  ∀ (D : Type u) [AddCommGroup D], Function.Injective (f.rTensor D)

theorem TensorMonic.of_pure {f : A →ₗ[ℤ] B} (h : PureAddEmbedding f.toAddMonoidHom) :
    TensorMonic f := fun _ _ => pure_rTensor_injective f h

theorem TensorMonic.of_equiv (e : A ≃ₗ[ℤ] B) : TensorMonic e.toLinearMap := by
  intro D _
  exact (LinearEquiv.rTensor D e).injective

theorem TensorMonic.comp {g : B →ₗ[ℤ] C} {f : A →ₗ[ℤ] B}
    (hg : TensorMonic g) (hf : TensorMonic f) : TensorMonic (g.comp f) := by
  intro D _
  rw [LinearMap.rTensor_comp]
  exact (hg D).comp (hf D)

theorem TensorMonic.rTensor {f : A →ₗ[ℤ] B} (hf : TensorMonic f) (Q : Type u)
    [AddCommGroup Q] : TensorMonic (f.rTensor Q) := by
  intro D _ x y hxy
  have hassoc (z : (A ⊗[ℤ] Q) ⊗[ℤ] D) :
      f.rTensor (Q ⊗[ℤ] D) (TensorProduct.assoc ℤ A Q D z) =
        TensorProduct.assoc ℤ B Q D ((f.rTensor Q).rTensor D z) := by
    have step := TensorProduct.map_map_assoc f (LinearMap.id : Q →ₗ[ℤ] Q)
      (LinearMap.id : D →ₗ[ℤ] D) z
    simp only [TensorProduct.map_id] at step
    with_unfolding_all exact step
  have hb :
      TensorProduct.assoc ℤ B Q D ((f.rTensor Q).rTensor D x) =
        TensorProduct.assoc ℤ B Q D ((f.rTensor Q).rTensor D y) := by
    with_unfolding_all
      exact congrArg (fun z : (B ⊗[ℤ] Q) ⊗[ℤ] D => TensorProduct.assoc ℤ B Q D z) hxy
  with_unfolding_all
    exact (TensorProduct.assoc ℤ A Q D).injective
      ((hf (Q ⊗[ℤ] D)) ((hassoc x).trans (hb.trans (hassoc y).symm)))

end TensorStable


end InvariantsUniversality.LastLayer1581

end
end

section

open scoped TensorProduct

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root.Ch17.JointGroups

universe u v

section TensorStable

variable {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

theorem TensorMonic.lTensor {f : A →ₗ[ℤ] B} (hf : TensorMonic f) (Q : Type u)
    [AddCommGroup Q] : TensorMonic (f.lTensor Q) := by
  rw [← LinearMap.comm_comp_rTensor_comp_comm_eq]
  exact (TensorMonic.of_equiv (TensorProduct.comm ℤ B Q)).comp
    ((hf.rTensor Q).comp (TensorMonic.of_equiv (TensorProduct.comm ℤ Q A)))

theorem TensorMonic.map {A' B' : Type u} [AddCommGroup A'] [AddCommGroup B']
    {f : A →ₗ[ℤ] B} {g : A' →ₗ[ℤ] B'} (hf : TensorMonic f) (hg : TensorMonic g) :
    TensorMonic (TensorProduct.map f g) := by
  rw [← LinearMap.lTensor_comp_rTensor]
  exact (hg.lTensor B).comp (hf.rTensor A')

theorem TensorMonic.injective {f : A →ₗ[ℤ] B} (hf : TensorMonic f) : Function.Injective f := by
  intro a b hab
  let oneU : ULift.{u} ℤ := ULift.up 1
  have h : a ⊗ₜ[ℤ] oneU = b ⊗ₜ[ℤ] oneU := by
    apply hf (ULift.{u} ℤ)
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hab]
  let read : A ⊗[ℤ] ULift.{u} ℤ →ₗ[ℤ] A :=
    (TensorProduct.rid ℤ A).toLinearMap.comp
      ((ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ).toLinearMap.lTensor A)
  have hread (z : A) : read (z ⊗ₜ[ℤ] oneU) = z := by
    let g : ULift.{u} ℤ →ₗ[ℤ] ℤ := (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ).toLinearMap
    change (TensorProduct.rid ℤ A) (g.lTensor A (z ⊗ₜ[ℤ] oneU)) = z
    have hg : g oneU = (1 : ℤ) := rfl
    have ht : g.lTensor A (z ⊗ₜ[ℤ] oneU) = z ⊗ₜ[ℤ] (1 : ℤ) :=
      (LinearMap.lTensor_tmul A g z oneU).trans (congrArg (fun t : ℤ => z ⊗ₜ[ℤ] t) hg)
    exact (congrArg (fun w : A ⊗[ℤ] ℤ => TensorProduct.rid ℤ A w) ht).trans
      ((TensorProduct.rid_tmul z (1 : ℤ)).trans (one_smul ℤ z))
  simpa only [hread] using congrArg read h

end TensorStable


end InvariantsUniversality.LastLayer1581

end
end

section

open scoped TensorProduct

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root.Ch17.JointGroups

universe u v

section FiniteTensor

variable {I : Type v} (A B : I → Type u) [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]

private theorem split_tensor_natural [DecidableEq I] (i : I)
    (f : ∀ j, A j →ₗ[ℤ] B j) :
    (LocalPhysicalTensor.equivPiTensorComplSingletonTensor ℤ B i).toLinearMap.comp
      (PiTensorProduct.map f) =
    (TensorProduct.map
      (PiTensorProduct.map (fun j : (({i} : Set I)ᶜ : Set I) => f j.val)) (f i)).comp
        (LocalPhysicalTensor.equivPiTensorComplSingletonTensor ℤ A i).toLinearMap := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.map_tprod, LocalPhysicalTensor.equivPiTensorComplSingletonTensor_tprod,
    TensorProduct.map_tmul]
  let J := ((Set.singleton i)ᶜ : Set I)
  let y : (j : J) → B j.val := fun j => f j.val (x j.val)
  let t : (⨂[ℤ] j : J, B j.val) ⊗[ℤ] B i :=
    (PiTensorProduct.tprod ℤ y) ⊗ₜ[ℤ] (f i (x i))
  exact (rfl : t = t)

private theorem split_empty_natural [IsEmpty I] (f : ∀ j, A j →ₗ[ℤ] B j) :
    (PiTensorProduct.isEmptyEquiv (R:=ℤ) (s:=B) I).toLinearMap.comp (PiTensorProduct.map f) =
      (PiTensorProduct.isEmptyEquiv (R:=ℤ) (s:=A) I).toLinearMap := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.map_tprod, PiTensorProduct.isEmptyEquiv_apply_tprod]

end FiniteTensor

/-- The original empty tensor has scalar value in ℤ. Lift that scalar
carrier to u before applying the same-universe TensorMonic calculus. -/
private theorem finite_pi_tensor_monic_empty {I : Type} [IsEmpty I]
    (A B : I → Type u) [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
    (f : ∀ j, A j →ₗ[ℤ] B j) : TensorMonic (PiTensorProduct.map f) := by
  let e : ℤ ≃ₗ[ℤ] ULift.{u} ℤ :=
    (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ).symm
  let EA : (⨂[ℤ] j : I, A j) ≃ₗ[ℤ] ULift.{u} ℤ :=
    (PiTensorProduct.isEmptyEquiv (R:=ℤ) (s:=A) I).trans e
  let EB : (⨂[ℤ] j : I, B j) ≃ₗ[ℤ] ULift.{u} ℤ :=
    (PiTensorProduct.isEmptyEquiv (R:=ℤ) (s:=B) I).trans e
  have hMap : PiTensorProduct.map f = EB.symm.toLinearMap.comp EA.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply EB.injective
    change EB (PiTensorProduct.map f x) = EB (EB.symm (EA x))
    have hx :
        (PiTensorProduct.isEmptyEquiv (R:=ℤ) (s:=B) I) (PiTensorProduct.map f x) =
          (PiTensorProduct.isEmptyEquiv (R:=ℤ) (s:=A) I) x :=
      DFunLike.congr_fun (split_empty_natural A B f) x
    have he : EB (PiTensorProduct.map f x) = EA x :=
      congrArg (fun z : ℤ => e z) hx
    exact he.trans (EB.apply_symm_apply (EA x)).symm
  have hEA : TensorMonic EA.toLinearMap := TensorMonic.of_equiv EA
  have hEB : TensorMonic EB.symm.toLinearMap := TensorMonic.of_equiv EB.symm
  have h : TensorMonic (EB.symm.toLinearMap.comp EA.toLinearMap) := TensorMonic.comp hEB hEA
  exact Eq.mp (congrArg (fun g => TensorMonic g) hMap.symm) h

/-- One actual successor step, using the already checked naturality square. -/
private theorem finite_pi_tensor_monic_next {I : Type} [DecidableEq I]
    (A B : I → Type u) [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
    (i : I) (f : ∀ j, A j →ₗ[ℤ] B j)
    (hi : TensorMonic (f i))
    (hrest : TensorMonic
      (PiTensorProduct.map (fun j : (({i} : Set I)ᶜ : Set I) => f j.val))) :
    TensorMonic (PiTensorProduct.map f) := by
  let J := (({i} : Set I)ᶜ : Set I)
  let EA : (⨂[ℤ] j : I, A j) ≃ₗ[ℤ] ((⨂[ℤ] j : J, A j.val) ⊗[ℤ] A i) :=
    LocalPhysicalTensor.equivPiTensorComplSingletonTensor ℤ A i
  let EB : (⨂[ℤ] j : I, B j) ≃ₗ[ℤ] ((⨂[ℤ] j : J, B j.val) ⊗[ℤ] B i) :=
    LocalPhysicalTensor.equivPiTensorComplSingletonTensor ℤ B i
  let G : ((⨂[ℤ] j : J, A j.val) ⊗[ℤ] A i) →ₗ[ℤ] ((⨂[ℤ] j : J, B j.val) ⊗[ℤ] B i) :=
    TensorProduct.map (PiTensorProduct.map (fun j : J => f j.val)) (f i)
  have hMap : PiTensorProduct.map f = EB.symm.toLinearMap.comp (G.comp EA.toLinearMap) := by
    apply LinearMap.ext
    intro x
    apply EB.injective
    change EB (PiTensorProduct.map f x) = EB (EB.symm (G (EA x)))
    have hx : EB (PiTensorProduct.map f x) = G (EA x) :=
      DFunLike.congr_fun (split_tensor_natural A B i f) x
    exact hx.trans (EB.apply_symm_apply (G (EA x))).symm
  have hG : TensorMonic G := TensorMonic.map hrest hi
  have hEA : TensorMonic EA.toLinearMap := TensorMonic.of_equiv EA
  have hEB : TensorMonic EB.symm.toLinearMap := TensorMonic.of_equiv EB.symm
  have hGE : TensorMonic (G.comp EA.toLinearMap) := TensorMonic.comp hG hEA
  have h : TensorMonic (EB.symm.toLinearMap.comp (G.comp EA.toLinearMap)) :=
    TensorMonic.comp hEB hGE
  exact Eq.mp (congrArg (fun g => TensorMonic g) hMap.symm) h

private theorem finite_tensor_compl_card_lt (I : Type) [Fintype I] (i : I)
    [Fintype (({i} : Set I)ᶜ : Set I)] :
    Fintype.card (({i} : Set I)ᶜ : Set I) < Fintype.card I := by
  apply Fintype.card_lt_of_injective_not_surjective
    (fun j : (({i} : Set I)ᶜ : Set I) => j.val) Subtype.val_injective
  intro hs
  obtain ⟨j,hj⟩ := hs i
  exact j.property (Set.mem_singleton_iff.mpr hj)

/-- All finite physical intervals are covered, including an empty tensor of scalars. The proof
replaces one genuine finite slot at a time, deriving injectivity from the proved binary
tensor-preservation property, not from assumed injectivity on the tensor words. -/
private theorem finite_pi_tensor_monic_aux (n : ℕ) :
    ∀ (I : Type) [Fintype I] (A B : I → Type u) [∀ i, AddCommGroup (A i)]
      [∀ i, AddCommGroup (B i)], Fintype.card I = n →
      ∀ (f : ∀ i, A i →ₗ[ℤ] B i), (∀ i, TensorMonic (f i)) →
        TensorMonic (PiTensorProduct.map f) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro I hI A B hA hB hCard f hf
      classical
      by_cases h : Nonempty I
      · obtain ⟨i⟩ := h
        let J := (({i} : Set I)ᶜ : Set I)
        let _ : Fintype J := Fintype.ofFinite J
        have hJ : Fintype.card J < Fintype.card I := finite_tensor_compl_card_lt I i
        have hlt : Fintype.card J < n := hJ.trans_le hCard.le
        let fc : (j : J) → A j.val →ₗ[ℤ] B j.val := fun j => f j.val
        have hfc (j : J) : TensorMonic (fc j) := hf j.val
        have hrest : TensorMonic (PiTensorProduct.map fc) :=
          ih (Fintype.card J) hlt J (fun j => A j.val) (fun j => B j.val) rfl fc hfc
        exact finite_pi_tensor_monic_next A B i f (hf i) hrest
      · let _ : IsEmpty I := ⟨fun i => h ⟨i⟩⟩
        exact finite_pi_tensor_monic_empty A B f


theorem pure_finite_pi_tensor_injective {I : Type} [Fintype I]
    {A B : I → Type u} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
    (f : ∀ i, A i →ₗ[ℤ] B i) (hf : ∀ i, PureAddEmbedding (f i).toAddMonoidHom) :
    Function.Injective (PiTensorProduct.map f) :=
  (finite_pi_tensor_monic_aux (Fintype.card I) I A B rfl f
    (fun i => TensorMonic.of_pure (hf i))).injective

end InvariantsUniversality.LastLayer1581

end
end

#print axioms InvariantsUniversality.LastLayer1581.pure_finite_pi_tensor_injective
