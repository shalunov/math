module
public import CompactCover
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

namespace Branch
open Polynomial

open IntermediateField
variable {L : Type} [Field L] [Algebra ℂ L] {t u : L}

/-- A primitive, integral plane equation. The kernel condition is exact,
so rational expressions can be transported to every chart. -/
structure Presentation (t u : L) where
  E : Eqn →+* L
  P : Eqn
  constant : ∀ c : ℂ, E (C (C c)) = algebraMap ℂ L c
  first : E (C X) = t
  second : E X = u
  monic : P.Monic
  positive : 0 < P.natDegree
  irr : Irreducible P
  kernel : ∀ Q, E Q = 0 ↔ P ∣ Q
  gen : adjoin ℂ {t,u} = ⊤

theorem pair_gen (hu : adjoin (adjoin ℂ {t}) {u} = ⊤) : adjoin ℂ {t,u} = ⊤ := by
  rw [← adjoin_simple_adjoin_simple,hu,restrictScalars_top]

theorem integral_plane (ht : Transcendental ℂ t)
    (hf : FiniteDimensional (adjoin ℂ {t}) L)
    (hu : adjoin (adjoin ℂ {t}) {u} = ⊤) : ∃ v, Nonempty (Presentation t v) := by
  let B := adjoin ℂ {t}
  let t' : B := ⟨t,mem_adjoin_simple_self ℂ t⟩
  let : Algebra ℂ[X] L := (aeval t : ℂ[X] →ₐ[ℂ] L).toRingHom.toAlgebra
  let : Algebra ℂ[X] B := (aeval t' : ℂ[X] →ₐ[ℂ] B).toRingHom.toAlgebra
  have tower : IsScalarTower ℂ[X] B L := IsScalarTower.of_algebraMap_eq fun p =>
    aeval_algHom_apply B.val t' p
  have hinj : Function.Injective (algebraMap ℂ[X] L) := transcendental_iff_injective.mp ht
  have hb : Function.Injective (algebraMap ℂ[X] B) := by
    intro a b eq
    apply hinj
    rw [IsScalarTower.algebraMap_apply ℂ[X] B L,IsScalarTower.algebraMap_apply ℂ[X] B L b,eq]
  have hfaith := (faithfulSMul_iff_algebraMap_injective ℂ[X] B).mpr hb
  have frac : IsFractionRing ℂ[X] B := by
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨p,q,h⟩ := (mem_adjoin_simple_iff ℂ z.val).mp z.property
    refine ⟨p,q,Subtype.ext ?_⟩
    change z.val = B.val ((algebraMap ℂ[X] B) p / (algebraMap ℂ[X] B) q)
    rw [map_div₀]
    exact h.trans (congrArg₂ (· / ·) (aeval_algHom_apply B.val t' p) (aeval_algHom_apply B.val t' q))
  have ha : IsAlgebraic ℂ[X] u :=
    (IsFractionRing.isAlgebraic_iff ℂ[X] B L).mpr (IsIntegral.of_finite B u).isAlgebraic
  obtain ⟨a,ha,hi⟩ := ha.exists_integral_multiple
  let v := a • u
  let P := minpoly ℂ[X] v
  have hm : P.Monic := minpoly.monic hi
  have hir : Irreducible P := minpoly.irreducible hi
  have hh : Irreducible (P.map (algebraMap ℂ[X] B)) :=
    (hm.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := B)).mp hir
  have hp : P.map (algebraMap ℂ[X] B) = minpoly B v :=
    minpoly.eq_of_irreducible_of_monic hh
      (by rw [aeval_map_algebraMap,minpoly.aeval]) (hm.map _)
  refine ⟨v,⟨⟨(aeval v : Eqn →ₐ[ℂ[X]] L).toRingHom,P,?_,?_,?_,hm,minpoly.natDegree_pos hi,hir,?_,?_⟩⟩⟩
  · intro c
    exact (aeval_C v (C c)).trans (aeval_C t c)
  · exact (aeval_C v (X : ℂ[X])).trans (aeval_X t)
  · exact aeval_X v
  · intro Q
    change (aeval v : Eqn →ₐ[ℂ[X]] L) Q = 0 ↔ _
    rw [← map_dvd_map _ hb hm,hp,← aeval_map_algebraMap B]
    exact ⟨minpoly.dvd _ _,fun h => by
      obtain ⟨g,hg⟩ := h
      rw [hg,map_mul,minpoly.aeval,zero_mul]⟩
  · apply pair_gen
    apply top_unique
    rw [← show adjoin B {u} = ⊤ from hu]
    apply adjoin_simple_le_iff.mpr
    have hn : algebraMap ℂ[X] L a ≠ 0 := (map_ne_zero_iff _ hinj).mpr ha
    have hc : algebraMap ℂ[X] L a ∈ adjoin B {v} := by
      rw [IsScalarTower.algebraMap_apply ℂ[X] B L]
      exact (adjoin B {v}).algebraMap_mem _
    have hd := (adjoin B {v}).div_mem (mem_adjoin_simple_self B v) hc
    simpa only [v,Algebra.smul_def,mul_div_cancel_left₀ _ hn] using hd


namespace Presentation
variable (D : Presentation t u)

theorem fractions (l : L) : ∃ A B, D.E B ≠ 0 ∧ l = D.E A / D.E B := by
  have h : l ∈ adjoin ℂ {t,u} := by rw [D.gen]; trivial
  induction h using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases hx with h|h
    · exact ⟨C X,1,by simp,by simp [D.first,show x = t from h]⟩
    · exact ⟨X,1,by simp,by simp [D.second,show x = u from h]⟩
  | algebraMap c => exact ⟨C (C c),1,by simp,by simp [D.constant]⟩
  | inv x _ h =>
    obtain ⟨A,B,hB,hx⟩ := h
    by_cases he : D.E A = 0
    · exact ⟨0,1,by simp,by simp [hx,he]⟩
    exact ⟨B,A,he,by rw [hx,inv_div]⟩
  | add x y _ _ h k =>
    obtain ⟨A,B,hB,hx⟩ := h
    obtain ⟨C,D',hD,hy⟩ := k
    exact ⟨A * D' + B * C,B * D',by rw [map_mul]; exact mul_ne_zero hB hD,
      by simp only [hx,hy,map_mul,map_add]; field_simp⟩
  | mul x y _ _ h k =>
    obtain ⟨A,B,hB,hx⟩ := h
    obtain ⟨C,D',hD,hy⟩ := k
    exact ⟨A*C,B*D',by rw [map_mul]; exact mul_ne_zero hB hD,
      by rw [hx,hy,map_mul,map_mul,div_mul_div_comm]⟩

theorem nonvanishing {Q : Eqn} (hn : D.E Q ≠ 0) :
    ∀ᶠ z in cofinite, ∀ w, val D.P z w = 0 → val Q z w ≠ 0 := by
  let K := FractionRing ℂ[X]
  let i := algebraMap ℂ[X] K
  have hi := (D.monic.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := K)).mp D.irr
  have hc : IsCoprime (D.P.map i) (Q.map i) :=
    hi.coprime_iff_not_dvd.mpr (by rw [map_dvd_map _ (IsFractionRing.injective _ _) D.monic, ← D.kernel]; exact hn)
  obtain ⟨d,hd,U,V,h⟩ := clear_pair hc
  filter_upwards [(finite_setOfPred_isRoot hd).compl_mem_cofinite] with z hz w hw hq
  have he := congrArg (fun T => val T z w) h
  simp only [val,spec,Polynomial.map_add,Polynomial.map_mul,map_C,eval_add,eval_mul,
    eval_C,coe_evalRingHom] at he hw hq
  rw [hw,hq,mul_zero,mul_zero,add_zero] at he
  exact hz he.symm

def num (x : L) := (D.fractions x).choose
def den (x : L) := (D.fractions x).choose_spec.choose

theorem rep (x : L) : D.E (D.den x) ≠ 0 ∧ x = D.E (D.num x) / D.E (D.den x) :=
  (D.fractions x).choose_spec.choose_spec

end Presentation

namespace System
variable {P : Eqn} (S : System P)

def poly (p : S.Space) : Eqn →+* ℂ :=
  (evalRingHom (S.w p)).comp (mapRingHom (evalRingHom (S.t p)))

theorem poly_eval (p : S.Space) (A : Eqn) : S.poly p A = val A (S.t p) (S.w p) := rfl

theorem poly_mer (p : S.Space) (A : Eqn) :
    MeromorphicAt (fun z => S.poly (S.U p z) A) 0 := by
  induction A using Polynomial.induction_on with
  | C R =>
    simp only [poly_eval,val,spec,map_C,eval_C,coe_evalRingHom]
    induction R using Polynomial.induction_on with
    | C c => simp only [eval_C]; exact MeromorphicAt.const _ _
    | add a b h k => simp only [eval_add]; exact h.fun_add k
    | monomial n a h =>
      rw [pow_succ,← mul_assoc]
      simp only [eval_mul,eval_X] at h ⊢
      exact h.fun_mul (S.meromorphic_t p)
  | add a b h k => simp only [map_add]; exact h.fun_add k
  | monomial n a h =>
    rw [pow_succ,← mul_assoc]
    have hX (q : S.Space) : S.poly q Polynomial.X = S.w q := by simp [poly_eval,val,spec]
    simp only [map_mul,hX] at h ⊢
    exact h.fun_mul (S.meromorphic_w p)
end System

end Branch
end EAC.ResultI
end
