import PID.Smith
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Closing the named candidates inside a large module

Adapt the finite-stage closure argument of JointGroupsFinitaryClosureBoundExact
to a countable collection of operations together with every scalar in R.
The cardinal bound does not require closure under countable powers.
-/

namespace PIDVariant
noncomputable section
open scoped Cardinal
universe u

namespace SmallClosure
section FinitaryClosure
variable {X I : Type u} (n : I → ℕ) (f : ∀ i, (Fin (n i) → X) → X)

def closureStep (K : Set X) : Set X :=
  K ∪ Set.range (fun u : Σ i, Fin (n i) → K => f u.1 (fun j => (u.2 j).val))

def closureStages (K : Set X) : ℕ → Set X
  | 0 => K
  | d+1 => closureStep n f (closureStages K d)

def closureSubstructure (K : Set X) : Set X :=
  ⋃ d, closureStages n f K d

theorem closureSteps_mono (K : Set X) : Monotone (closureStages n f K) :=
  monotone_nat_of_le_succ (fun _ => Set.subset_union_left)

theorem closureSubstructure_contains (K : Set X) :
    K ⊆ closureSubstructure n f K :=
  Set.subset_iUnion (closureStages n f K) 0

theorem closureSubstructure_closed (K : Set X) (i : I)
    (x : Fin (n i) → closureSubstructure n f K) :
    f i (fun j => (x j).val) ∈ closureSubstructure n f K := by
  have hx (j : Fin (n i)) : ∃ N : ℕ, ∀ d ≥ N, (x j).val ∈ closureStages n f K d := by
    obtain ⟨N,hN⟩ := Set.mem_iUnion.mp (x j).property
    exact ⟨N,fun d hd => closureSteps_mono n f K hd hN⟩
  obtain ⟨N,hN⟩ := finite_eventual_bound _ hx
  apply Set.mem_iUnion.mpr
  exact ⟨N+1,Or.inr ⟨⟨i,fun j => ⟨(x j).val,hN N le_rfl j⟩⟩,rfl⟩⟩

theorem finFunction_card {a : Cardinal.{u}} (ha : ℵ₀ ≤ a)
    {Y : Type u} (h : Cardinal.mk Y ≤ a) (m : ℕ) : Cardinal.mk (Fin m → Y) ≤ a := by
  rw [Cardinal.mk_arrow,Cardinal.mk_fin,Cardinal.lift_uzero,Cardinal.lift_natCast]
  exact (Cardinal.power_le_power_right h).trans (Cardinal.power_nat_le ha)

theorem closureStep_card {a : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hI : Cardinal.mk I ≤ a) {K : Set X} (hK : Cardinal.mk K ≤ a) :
    Cardinal.mk (closureStep n f K) ≤ a := by
  have hfun (i : I) := finFunction_card ha hK (n i)
  have hSigma : Cardinal.mk (Σ i, Fin (n i) → K) ≤ a := by
    rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_sum _ (fun _ : I => a) hfun).trans ?_
    rw [Cardinal.sum_const']
    exact (mul_le_mul' hI le_rfl).trans_eq (Cardinal.mul_eq_self ha)
  dsimp only [closureStep]
  exact (Cardinal.mk_union_le _ _).trans
    ((add_le_add hK (Cardinal.mk_range_le.trans hSigma)).trans_eq (Cardinal.add_eq_self ha))

theorem closureSubstructure_card {a : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hI : Cardinal.mk I ≤ a) {K : Set X} (hK : Cardinal.mk K ≤ a) :
    Cardinal.mk (closureSubstructure n f K) ≤ a := by
  have h (d : ℕ) : Cardinal.mk (closureStages n f K d) ≤ a := by
    induction d with
    | zero => exact hK
    | succ d hd => exact closureStep_card n f ha hI hd
  unfold closureSubstructure
  have hU := Cardinal.mk_iUnion_le_lift (closureStages n f K)
  rw [Cardinal.mk_nat,Cardinal.lift_aleph0] at hU
  simp only [Cardinal.lift_uzero] at hU
  exact hU.trans ((mul_le_mul' ha (ciSup_le h)).trans_eq (Cardinal.mul_eq_self ha))
end FinitaryClosure

variable {R H I : Type u} [CommRing R] [AddCommGroup H] [Module R H] (n : I → ℕ)

abbrev arity (R : Type u) : I ⊕ R ⊕ Bool → ℕ
  | .inl i => n i
  | .inr (.inl _) => 1
  | .inr (.inr false) => 0
  | .inr (.inr true) => 2

def rule (ops : ∀ i, MultilinearMap R (fun _ : Fin (n i) => H) H) :
    (i : I ⊕ R ⊕ Bool) → (Fin (arity n R i) → H) → H
  | .inl i, x => ops i x
  | .inr (.inl d), x => d • x 0
  | .inr (.inr false), _ => 0
  | .inr (.inr true), x => x 0 + x 1

end SmallClosure

open SmallClosure

variable {R H I : Type u} [CommRing R] [AddCommGroup H] [Module R H]

theorem small_closed_submodule [Countable R] [Countable I] {b : Cardinal.{u}} (hb : ℵ₀ ≤ b)
    (n : I → ℕ) (ops : ∀ i, MultilinearMap R (fun _ : Fin (n i) => H) H)
    (seeds : Set H) (h : #seeds ≤ b) :
    ∃ K : Submodule R H, #K ≤ b ∧ seeds ⊆ K ∧
      ∀ i (x : Fin (n i) → H), (∀ j, x j ∈ K) → ops i x ∈ K := by
  let S := closureSubstructure (arity n R) (rule n ops) seeds
  have closed (i : I ⊕ R ⊕ Bool) (x : Fin (arity n R i) → S) :
      rule n ops i (fun j => (x j).val) ∈ S :=
    closureSubstructure_closed _ _ _ i x
  let K : Submodule R H :=
    { carrier := S
      zero_mem' := closed (.inr (.inr false)) (fun i => Fin.elim0 i)
      smul_mem' := fun d {x} hx => closed (.inr (.inl d)) (fun _ => ⟨x, hx⟩)
      add_mem' := fun {x y} hx hy =>
        closed (.inr (.inr true)) (fun j => if j = 0 then ⟨x, hx⟩ else ⟨y, hy⟩) }
  refine ⟨K, ?_, closureSubstructure_contains _ _ _, fun i x hx => ?_⟩
  · exact closureSubstructure_card _ _ hb (Cardinal.mk_le_aleph0.trans hb) h
  · exact closed (.inl i) (fun j => ⟨x j, hx j⟩)

theorem PureLinearEmbedding.restrict_codomain {A : Type*} [AddCommGroup A] [Module R A]
    {e : A →ₗ[R] H} (he : PureLinearEmbedding e) (K : Submodule R H) (hK : ∀ x, e x ∈ K) :
    PureLinearEmbedding (e.codRestrict K hK) :=
  PureLinearEmbedding.of_comp _ K.subtype he

#print axioms small_closed_submodule
#print axioms PureLinearEmbedding.restrict_codomain

end
end PIDVariant
