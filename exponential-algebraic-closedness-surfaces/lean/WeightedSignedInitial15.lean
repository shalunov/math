module
public import WeightedLocalInitial15
@[expose] public section
noncomputable section
open Set HahnSeries
namespace EAC.ResultI.Weighted15
open Count.HP.Path.Relative.Slab
variable {n:ℕ} {K:Type} [Field K]

theorem residue_mul (a b:Row n) (c d:K) :
    residueMonomial a c * residueMonomial b d = residueMonomial (a+b) (c*d) := by
  change (algebraMap (LaurentRing K n) _ _)*(algebraMap (LaurentRing K n) _ _)=_
  rw [←map_mul,AddMonoidAlgebra.single_mul_single]; rfl

/-- Actual Laurent order and actual residue of a signed normal-crossing
monomial *times any completed unit*. Positive/negative exponents are held
in separate multiindices, so there is no artificial coordinatewise sign
restriction on the order vector. -/
theorem signed_local_initial (w:Fin n→ℕ) (pos:∀i,w i≠0) (F:Branch K n)
    (unit:MvPowerSeries (Fin n) K) (hu:MvPowerSeries.coeff 0 unit≠0)
    (a b:Fin n→₀ℕ)
    (presentation:F * localBranch w pos (MvPowerSeries.monomial b 1) =
      localBranch w pos unit * localBranch w pos (MvPowerSeries.monomial a 1)) :
    F.orderTop=(((Finsupp.weight w a:ℕ):ℤ) - (Finsupp.weight w b:ℕ) : ℤ) ∧
    F.leadingCoeff=residueMonomial (exps a-exps b) (MvPowerSeries.coeff 0 unit) := by
  let A : ℤ := Finsupp.weight w a
  let B : ℤ := Finsupp.weight w b
  have hform : F = localBranch w pos unit *
      HahnSeries.single (A-B) (residueMonomial (exps a-exps b) (1:K)) := by
    apply mul_right_cancel₀ (show localBranch w pos (MvPowerSeries.monomial b (1:K)) ≠ 0 by
      rw [local_monomial];exact HahnSeries.single_ne_zero (residueMonomial_ne one_ne_zero))
    rw [presentation,local_monomial,local_monomial,mul_assoc,HahnSeries.single_mul_single,residue_mul]
    simp [A,B]
  obtain ⟨ho,hl⟩ := local_unit_initial w pos unit hu
  rw [hform,HahnSeries.orderTop_mul,ho,HahnSeries.orderTop_single (residueMonomial_ne one_ne_zero),
    zero_add,HahnSeries.leadingCoeff_mul,hl,HahnSeries.leadingCoeff_of_single,residue_mul]
  simp [A,B]

/-- Degree-two residues of the two actual rational functions, not just
dominance of the formal torus of parameters, on this *one* local branch. -/
theorem independent_signed_pair (w:Fin 2→ℕ) (pos:∀i,w i≠0) (F:Fin 2→Branch K 2)
    (u:Fin 2→MvPowerSeries (Fin 2) K) (hu:∀i,MvPowerSeries.coeff 0 (u i)≠0)
    (a b:Fin 2→(Fin 2→₀ℕ))
    (common:∀i,F i * localBranch w pos (MvPowerSeries.monomial (b i) 1) =
      localBranch w pos (u i) * localBranch w pos (MvPowerSeries.monomial (a i) 1))
    (det: let M (i j:Fin 2):ℤ := exps (a i) j-exps (b i) j
          M 0 0 * M 1 1-M 0 1*M 1 0≠0) :
    (∀i, (F i).orderTop=(((Finsupp.weight w (a i):ℕ):ℤ) - (Finsupp.weight w (b i):ℕ) : ℤ)) ∧
    AlgebraicIndependent K (fun i=>(F i).leadingCoeff) := by
  let M (i:Fin 2):Row 2 := exps (a i)-exps (b i)
  let c (i:Fin 2) : Kˣ:= Units.mk0 (MvPowerSeries.coeff 0 (u i)) (hu i)
  have form (i:Fin 2) := signed_local_initial w pos (F i) (u i) (hu i) (a i) (b i) (common i)
  refine ⟨fun i=>(form i).1,?_⟩
  have hm : (![![M 0 0,M 0 1],![M 1 0,M 1 1]]:Rows 2 2)=M := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have ind := crossing_residue_independent (M 0 0) (M 0 1) (M 1 0) (M 1 1) det c
  rw [hm] at ind
  exact (show (fun i=>(F i).leadingCoeff)=(fun i=>residueMonomial (M i) (c i:K)) from
    funext fun i=>(form i).2) ▸ ind

end EAC.ResultI.Weighted15
end
