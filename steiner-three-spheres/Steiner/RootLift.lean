module
public import Steiner.SplittingGroup
public import Steiner.ResidueQuintic

@[expose] public section

noncomputable section
namespace Steiner.Arithmetic
open Polynomial Elim

variable {K : Type} [Field K] [Algebra ℚ K] {p : ℤ[X]}

def liftRoot (hm : p.Monic)
    (x : (p.map (algebraMap ℤ ℚ)).rootSet K) : integralClosure ℤ K :=
  ⟨x.val, p, hm, by
    have h := aeval_eq_zero_of_mem_rootSet x.property
    rw [aeval_map_algebraMap] at h
    exact h⟩

lemma liftOnto (hm : p.Monic)
    (hs : (p.map (algebraMap ℤ (integralClosure ℤ K))).Splits)
    {E : Type} [Field E] (φ : integralClosure ℤ K →+* E)
    {y : E} (hy : aeval y p = 0) :
    ∃ x : (p.map (algebraMap ℤ ℚ)).rootSet K, φ (liftRoot hm x) = y := by
  have h : y ∈ p.rootSet E := hm.mem_rootSet.mpr hy
  rw [← hs.image_rootSet_of_map_ne_zero φ.toIntAlgHom (hm.map _).ne_zero] at h
  obtain ⟨z,hz,he⟩ := h
  have h₁ : z.val ∈ (p.map (algebraMap ℤ ℚ)).rootSet K := by
    rw [(hm.map _).mem_rootSet,aeval_map_algebraMap]
    change aeval ((integralClosure ℤ K).val z) p = 0
    rw [aeval_algHom_apply,hm.mem_rootSet.mp hz,map_zero]
  exact ⟨⟨z.val,h₁⟩,he⟩

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

variable {E : Type} [Field E] [Algebra (ZMod 19) E]

lemma fixedInt (a : ℤ) (m : ℕ) :
    (algebraMap ℤ E a)^(19^m) = algebraMap ℤ E a := by
  let w := algebraMap (ZMod 19) E
  let v := algebraMap ℤ (ZMod 19)
  have eq : algebraMap ℤ E = w.comp v := Subsingleton.elim _ _
  have hl := FiniteField.pow_card (v a)
  rw [ZMod.card] at hl
  rw [eq,RingHom.comp_apply,← map_pow]
  congr 1
  induction m with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_mul,ih]; exact hl

namespace Certificate

variable {f : ℤ[X]} (h : Certificate f)
include h

lemma resData (hv : (f.integralNormalization.map (algebraMap ℤ E)).Splits) :
    algebraMap ℤ E f.leadingCoeff ≠ 0 ∧
    f.map (algebraMap ℤ E) = octic X ∧
    (octic (X:E[X])).Splits ∧ octic (X:E[X]) ≠ 0 := by
  let w := algebraMap (ZMod 19) E
  let v := algebraMap ℤ (ZMod 19)
  let u := algebraMap ℤ E
  have eq : u = w.comp v := Subsingleton.elim _ _
  have hl : u f.leadingCoeff ≠ 0 := by
    rw [eq]
    exact (map_ne_zero_iff w w.injective).mpr h.leading19
  have hmap : f.map u = octic X := by
    rw [eq,← Polynomial.map_map,show f.map v = octic X from h.nineteen, octic_map]
  have hz : f.map u ≠ 0 := by
    have hd := (natDegree_map_eq_iff.mpr (Or.inl hl))
    intro he
    rw [he,natDegree_zero,h.deg] at hd
    contradiction
  exact ⟨hl,hmap,hmap ▸ unscale hz (by rw [integralNormalization_map _ _ hl]; exact hv),hmap ▸ hz⟩

omit [Algebra (ZMod 19) E] in
lemma liftOctic (hs : (f.integralNormalization.map (algebraMap ℤ (integralClosure ℤ K))).Splits)
    (φ : integralClosure ℤ K →+* E)
    (hl : algebraMap ℤ E f.leadingCoeff ≠ 0) (hm : f.map (algebraMap ℤ E) = octic X)
    {y : E} (hy : octic y = 0) :
    ∃ x : (f.integralNormalization.map (algebraMap ℤ ℚ)).rootSet K,
      φ (liftRoot (monic_integralNormalization h.nonzero) x) / algebraMap ℤ E f.leadingCoeff = y := by
  have hz : aeval (algebraMap ℤ E f.leadingCoeff * y) f.integralNormalization = 0 := by
    have he : eval y (octic (X:E[X])) = octic y := by
      change evalRingHom y (octic X) = octic y
      rw [octic_naturality]; simp
    rw [aeval_def, integralNormalization_eval₂_leadingCoeff_mul (by rw [h.deg]; decide),
      ← eval_map,hm,he,hy,mul_zero]
  obtain ⟨x,hx⟩ := liftOnto (monic_integralNormalization h.nonzero) hs φ hz
  exact ⟨x,by rw [hx,mul_div_cancel_left₀ _ hl]⟩

end Certificate
end Steiner.Arithmetic
