module
public import WeightedCrossingPair15
public import SlabHypersurface14
@[expose] public section
noncomputable section
open Set Matrix AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15
open Count.HP.Path.Relative.Slab
variable {n k:ℕ} {K:Type} [Field K]

abbrev ResidueField (K:Type) [Field K] (n:ℕ) := FractionRing (LaurentRing K n)

def rowPush (A:Rows k n) : Row k →+ Row n where
  toFun v := v ᵥ* A
  map_zero' := Matrix.zero_vecMul _
  map_add' _ _ := Matrix.add_vecMul _ _ _

def rowUnit (c:Fin k→Kˣ) : Multiplicative (Row k) →* Kˣ where
  toFun a := ∏ i,c i ^ a.toAdd i
  map_one' := by simp
  map_mul' a b := by change (∏i,c i ^ (a.toAdd i + b.toAdd i))=_; simp [zpow_add,Finset.prod_mul_distrib]

def residueMonomial (a:Row n) (c:K) : ResidueField K n :=
  algebraMap (LaurentRing K n) _ (AddMonoidAlgebra.single a c)

theorem independent_residues (A:Rows k n) (inj:Function.Injective (rowPush A)) (c:Fin k→Kˣ) :
    AlgebraicIndependent K (fun i=>residueMonomial (A i) (c i:K)) := by
  classical
  let f := coset (rowPush A) (rowUnit c)
  have hi : Function.Injective f := (injective_iff_map_eq_zero _).mpr fun x hx=>by
    by_contra ne
    exact coset_nonzero (rowPush A) (rowUnit c) ne inj.injOn hx
  let g := IsScalarTower.toAlgHom K (LaurentRing K n) (ResidueField K n)
  have hg : Function.Injective g := IsFractionRing.injective _ _
  have ind := (((MvPolynomial.algebraicIndependent_X (Fin k) K).map' polyAlgebra_inj).map' hi).map' hg
  convert ind using 1
  funext i
  change residueMonomial (A i) (c i:K) =
    g (f (polyAlgebra (MvPolynomial.X i)))
  change _ = g (coset _ _ (polynomialIncl (AddMonoidAlgebra.single (Finsupp.single i 1) (1:K))))
  rw [incl_single,coset_single,one_mul]
  have e : exps (Finsupp.single i 1) = Pi.single i (1:ℤ) := by
    ext j; by_cases h:i=j <;> simp [exps,Pi.single_apply,Finsupp.single_apply,h]
  rw [e]
  have hA : rowPush A (Pi.single i 1) = A i := by
    ext j
    simp [rowPush,Matrix.vecMul,dotProduct,Pi.single_apply]
  have hC : rowUnit c (.ofAdd (Pi.single i 1)) = c i := by
    simp [rowUnit,Pi.single_apply]
  rw [hA,hC]
  rfl

theorem crossing_residue_independent (a b c d : ℤ) (det:a*d-b*c≠0)
    (u:Fin 2→Kˣ) :
    AlgebraicIndependent K (fun i=>residueMonomial ((![![a,b],![c,d]]:Rows 2 2) i) (u i:K)) := by
  apply independent_residues _ _ u
  intro x y eq
  have e0 := congrFun eq 0
  have e1 := congrFun eq 1
  simp [rowPush,Matrix.vecMul,dotProduct,Fin.sum_univ_two] at e0 e1
  have h0 : (x 0-y 0)*(a*d-b*c)=0 := by linear_combination d*e0-c*e1
  have h1 : (x 1-y 1)*(a*d-b*c)=0 := by linear_combination a*e1-b*e0
  ext i
  fin_cases i
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right det)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right det)

end EAC.ResultI.Weighted15
end
