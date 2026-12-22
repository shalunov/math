module
public import WeightedScaledCrossing15
@[expose] public section
noncomputable section
open Set HahnSeries Matrix AddMonoidAlgebra
namespace EAC.ResultI.Weighted15
open Count.HP.Path.Relative.Slab
variable {K L E:Type} [Field K] [Field L] [Field E]

def dilationDegree : (Fin 2→₀ℕ) →+ (Fin 2→₀ℕ) where
  toFun a:=a+Finsupp.single 0 (a 1)
  map_zero' := by simp
  map_add' a b := by simp [Finsupp.single_add];abel

theorem dilationDegree_inj : Function.Injective dilationDegree := by
  intro a b eq
  have z:=congrArg (fun v:Fin 2→₀ℕ=>v 0) eq
  have o:=congrArg (fun v:Fin 2→₀ℕ=>v 1) eq
  simp [dilationDegree,Finsupp.single_apply] at z o
  ext i;fin_cases i
  · change a 0=b 0;omega
  · exact o

/-- A genuine direction varying over the boundary function field and a
separate transcendental dilation yield two independent homogeneous
coordinates, not merely a one-dimensional cone. -/
theorem multiply_second [Algebra K E] {x r:E} (ind:AlgebraicIndependent K (![x,r]:Fin 2→E)) :
    AlgebraicIndependent K (![x,x*r]:Fin 2→E) := by
  let g : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K := mapDomainAlgHom K K dilationDegree
  have gi : Function.Injective g:=mapDomain_injective dilationDegree_inj
  let f:=MvPolynomial.aeval (R:=K) (![x,r]:Fin 2→E)
  have fi:Function.Injective f:=algebraicIndependent_iff_injective_aeval.mp ind
  apply algebraicIndependent_iff_injective_aeval.mpr
  suffices h : MvPolynomial.aeval (R:=K) (![x,x*r]:Fin 2→E) = f.comp g by
    rw [h];exact fi.comp gi
  ext i
  change _=f (g (MvPolynomial.X i))
  rw [MvPolynomial.aeval_X]
  have sh : g (MvPolynomial.X i)=MvPolynomial.monomial (dilationDegree (Finsupp.single i 1)) (1:K) :=
    mapDomain_single ..
  rw [sh]
  change _=MvPolynomial.aeval _ _
  rw [MvPolynomial.aeval_monomial]
  fin_cases i <;> simp [dilationDegree,Finsupp.prod_add_index,Finset.prod_ite, mul_comm]

theorem independent_dilates [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    (x:E) (tx:Transcendental L x) (r:L) (tr:Transcendental K r) :
    AlgebraicIndependent K (![x,x*algebraMap L E r]:Fin 2→E) := by
  apply multiply_second
  have hr:AlgebraicIndependent K (fun _:Unit=>r):=algebraicIndependent_unique_type_iff.mpr tr
  have hx:AlgebraicIndependent L (fun _:Unit=>x):=algebraicIndependent_unique_type_iff.mpr tx
  let j:Fin 2→Unit⊕Unit:=![Sum.inl (),Sum.inr ()]
  have ji:Function.Injective j:=by intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | contradiction
  convert (hr.sumElim_comp hx).comp j ji using 1
  funext i;fin_cases i <;> rfl

theorem scale_transcendental {l:ℤ} (ne:l≠0) (c:L) (nc:c≠0) :
    Transcendental L (residueMonomial (![l]:Row 1) c) := by
  let M : Rows 1 1:=![![l]]
  have inj:Function.Injective (rowPush M) := by
    intro x y h
    have e:=congrFun h 0
    simp [M,rowPush,Matrix.vecMul,dotProduct,Fin.sum_univ_one] at e
    ext i;fin_cases i;exact e.resolve_right ne
  exact (independent_residues M inj (fun _=>Units.mk0 c nc)).transcendental 0

end EAC.ResultI.Weighted15
end
