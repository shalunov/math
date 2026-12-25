import IUPrinted15121ActualLocallyConstantPrimePowerReductionAndChineseFactors
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Field.ZMod

open scoped BigOperators
open Set Module

namespace InvariantsUniversality.ResidualDetector.ActualAffineCoefficient

universe u v
noncomputable section

variable {X : Type u} [TopologicalSpace X] {I : Type v} {p a : ℕ}

private theorem lcReduce_smul (ha : 0 < a) (r : ZMod (p ^ a))
    (f : LocallyConstant X (ZMod (p ^ a))) :
    lcReduce ha (r • f) = primePowerReduce ha r • lcReduce ha f := by
  apply LocallyConstant.ext
  intro x
  exact map_mul (primePowerReduce ha) r (f x)

private theorem nilScalar : (p : ZMod (p ^ a)) ^ a = 0 := by
  rw [← Nat.cast_pow,ZMod.natCast_self]

/-- The actual lift of a residue-field basis is independent in every
prime-power layer. No finite generation of the space is used. -/
theorem primePower_lift_independent (hp : 0 < p) (ha : 0 < a)
    (b : Basis I (ZMod p) (LocallyConstant X (ZMod p)))
    (v : I → LocallyConstant X (ZMod (p ^ a))) (hv : ∀ i, lcReduce ha (v i) = b i) :
    LinearIndependent (ZMod (p ^ a)) v := by
  classical
  apply linearIndependent_iff'.2
  intro s f hf
  have work (k j : ℕ) (hj : j + k = a) (r : I → ZMod (p ^ a))
      (h : ((p : ZMod (p ^ a)) ^ j) • (∑ i ∈ s, r i • v i) = 0) :
      ∀ i ∈ s, ((p : ZMod (p ^ a)) ^ j) * r i = 0 := by
    induction k generalizing j r with
    | zero =>
      have hja : j = a := (Nat.add_zero j).symm.trans hj
      intro i _
      rw [hja,nilScalar,zero_mul]
    | succ k ih =>
      have hlt : j < a := by
        rw [← hj]
        exact Nat.lt_add_of_pos_right (Nat.succ_pos k)
      have hmod := lcReduce_zero_of_prime_layer_annihilation hp hlt _ h
      have hsum : (∑ i ∈ s, primePowerReduce ha (r i) • b i) = 0 := by
        simpa only [map_sum,lcReduce_smul,hv] using hmod
      have hr : ∀ i ∈ s, primePowerReduce ha (r i) = 0 :=
        (linearIndependent_iff'.1 b.linearIndependent) s _ hsum
      let q (i : I) : ZMod (p ^ a) :=
        if hi : i ∈ s then Classical.choose ((primePowerReduce_eq_zero_iff hp ha (r i)).1 (hr i hi))
        else 0
      have hq (i : I) (hi : i ∈ s) : r i = (p : ZMod (p ^ a)) * q i := by
        have eq := Classical.choose_spec ((primePowerReduce_eq_zero_iff hp ha (r i)).1 (hr i hi))
        simpa only [q,dite_eq_left hi] using eq
      have hs : (∑ i ∈ s, r i • v i) =
          (p : ZMod (p ^ a)) • (∑ i ∈ s, q i • v i) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl (fun i hi => by rw [hq i hi,mul_smul])
      have next : ((p : ZMod (p ^ a)) ^ (j + 1)) • (∑ i ∈ s, q i • v i) = 0 := by
        rw [hs,← mul_smul,← pow_succ] at h
        exact h
      have hnext : j + 1 + k = a := (Nat.add_right_comm j 1 k).trans
        ((Nat.add_succ j k).symm.trans hj)
      intro i hi
      rw [hq i hi,← mul_assoc,← pow_succ]
      exact ih (j+1) hnext q next i hi
  have h0 : ((p : ZMod (p ^ a)) ^ 0) • (∑ i ∈ s, f i • v i) = 0 := by
    simpa only [pow_zero,one_smul] using hf
  intro i hi
  simpa only [pow_zero,one_mul] using work a 0 (Nat.zero_add a) f h0 i hi

/-- Repeated actual residue lifting spans the whole prime-power
coefficient space. Nilpotence is that of the same scalar p. -/
theorem primePower_lift_spans (hp : 0 < p) (ha : 0 < a)
    (b : Basis I (ZMod p) (LocallyConstant X (ZMod p)))
    (v : I → LocallyConstant X (ZMod (p ^ a))) (hv : ∀ i, lcReduce ha (v i) = b i) :
    ⊤ ≤ Submodule.span (ZMod (p ^ a)) (Set.range v) := by
  classical
  let S := Submodule.span (ZMod (p ^ a)) (Set.range v)
  let lift (r : ZMod p) : ZMod (p ^ a) := Classical.choose (primePowerReduce_surjective hp ha r)
  have hlift (r : ZMod p) : primePowerReduce ha (lift r) = r :=
    Classical.choose_spec (primePowerReduce_surjective hp ha r)
  have step (f : LocallyConstant X (ZMod (p ^ a))) :
      ∃ g ∈ S, ∃ h : LocallyConstant X (ZMod (p ^ a)),
        f = g + (p : ZMod (p ^ a)) • h := by
    let c := b.repr (lcReduce ha f)
    let g := ∑ i ∈ c.support, lift (c i) • v i
    have hS : g ∈ S :=
      S.sum_mem fun i _ => S.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
    have hgf : lcReduce ha g = lcReduce ha f := by
      change lcReduce ha (∑ i ∈ c.support, lift (c i) • v i) = lcReduce ha f
      simp only [map_sum,lcReduce_smul,hlift,hv]
      simpa only [Finsupp.linearCombination_apply,Finsupp.sum] using b.linearCombination_repr (lcReduce ha f)
    have hz : lcReduce ha (f - g) = 0 := by rw [map_sub,hgf,sub_self]
    obtain ⟨h,hh⟩ := (lcReduce_eq_zero_iff hp ha (f - g)).1 hz
    exact ⟨g,hS,h,(sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)⟩
  have work (j : ℕ) (f : LocallyConstant X (ZMod (p ^ a))) :
      ∃ g ∈ S, ∃ h : LocallyConstant X (ZMod (p ^ a)),
        f = g + ((p : ZMod (p ^ a)) ^ j) • h := by
    induction j with
    | zero => exact ⟨0,S.zero_mem,f,by rw [pow_zero,one_smul,zero_add]⟩
    | succ j ih =>
      obtain ⟨g,hg,h,hh⟩ := ih
      obtain ⟨u,hu,k,hk⟩ := step h
      refine ⟨g + ((p : ZMod (p ^ a)) ^ j) • u,S.add_mem hg (S.smul_mem _ hu),k,?_⟩
      rw [hh,hk,smul_add,← mul_smul,← pow_succ,add_assoc]
  intro f _
  obtain ⟨g,hg,h,eq⟩ := work a f
  rw [nilScalar,zero_smul,add_zero] at eq
  exact eq.symm ▸ hg

/-- Arbitrary lifts of the residue basis work. For the distinguished
basis vector the lift is the very same constant 1. -/
def primePowerLiftedBasis (hp : 0 < p) (ha : 0 < a)
    (b : Basis I (ZMod p) (LocallyConstant X (ZMod p)))
    (v : I → LocallyConstant X (ZMod (p ^ a))) (hv : ∀ i, lcReduce ha (v i) = b i) :
    Basis I (ZMod (p ^ a)) (LocallyConstant X (ZMod (p ^ a))) :=
  Basis.mk (primePower_lift_independent hp ha b v hv) (primePower_lift_spans hp ha b v hv)

theorem exists_primePower_basis_with_one [Nonempty X] {p a : ℕ} (hp : Nat.Prime p) (ha : 0 < a) :
    ∃ (I : Type u) (b : Basis I (ZMod (p ^ a)) (LocallyConstant X (ZMod (p ^ a)))),
      ∃ i, b i = 1 := by
  classical
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have one_ne_zero' : (1 : LocallyConstant X (ZMod p)) ≠ 0 := by
    obtain ⟨x⟩ := ‹Nonempty X›
    intro eq
    exact one_ne_zero (congrArg (fun f : LocallyConstant X (ZMod p) => f x) eq)
  let s : Set (LocallyConstant X (ZMod p)) := {1}
  have hs : LinearIndepOn (ZMod p) id s := (linearIndepOn_singleton_iff (ZMod p)).2 one_ne_zero'
  let I : Type u := hs.extend (Set.subset_univ s)
  let b : Basis I (ZMod p) (LocallyConstant X (ZMod p)) := Basis.extend hs
  let i₀ : I := ⟨1,hs.subset_extend (Set.subset_univ s) (by change (1 : LocallyConstant X (ZMod p)) ∈ s; simp [s])⟩
  have hb : b i₀ = 1 := Basis.extend_apply_self hs i₀
  let v (i : I) : LocallyConstant X (ZMod (p ^ a)) :=
    if i = i₀ then 1 else Classical.choose (lcReduce_surjective hp.pos ha (b i))
  have hv (i : I) : lcReduce ha (v i) = b i := by
    by_cases h : i = i₀
    · subst i
      rw [show v i₀ = 1 from ite_eq_left rfl,map_one,hb]
    · exact (congrArg (lcReduce ha) (show v i = _ from ite_eq_right h)).trans
        (Classical.choose_spec (lcReduce_surjective hp.pos ha (b i)))
  refine ⟨I,primePowerLiftedBasis hp.pos ha b v hv,i₀,?_⟩
  rw [primePowerLiftedBasis,Basis.mk_apply]
  exact ite_eq_left rfl

end
end InvariantsUniversality.ResidualDetector.ActualAffineCoefficient

#print axioms InvariantsUniversality.ResidualDetector.ActualAffineCoefficient.primePower_lift_independent
#print axioms InvariantsUniversality.ResidualDetector.ActualAffineCoefficient.primePower_lift_spans
#print axioms InvariantsUniversality.ResidualDetector.ActualAffineCoefficient.exists_primePower_basis_with_one
