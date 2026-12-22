module
public import StrictArcFields15
public import WeightedNestedFiber16
@[expose] public section
noncomputable section
open Set Algebra Cardinal MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16
open StrictCone
variable {K:Type} [Field K] [Algebra ℂ K] {a b:ℕ}

/-- The Ax rank surplus from a genuine one-dimensional leaf forces all the
new exponentials to be algebraically independent over the *whole* old
function field, not merely independent modulo old exponential monomials. -/
theorem over_leaf_field (L:IntermediateField ℂ K)(bound:trdeg ℂ L≤(a:Cardinal)+1)
    (x:Fin (a+b)→K)(old:Fin a→K)(y:Fin b→K)(incl:∀j,x j∈L)(prior:∀j,old j∈L)
    (ax:∃e:Fin (a+b+1)→Coord (a+b),AlgebraicIndependent ℂ (fun j=>Sum.elim x (Fin.append old y) (e j))):
    AlgebraicIndependent L y:=by
  classical
  let T:=MvPolynomial (Fin b) L
  let g:T→ₐ[ℂ]K:=(aeval (R:=L) y).restrictScalars ℂ
  let f:Coord (a+b)→T:=Sum.elim (fun i=>C ⟨x i,incl i⟩) (Fin.append (fun i=>C ⟨old i,prior i⟩) X)
  have val (i:Coord (a+b)):g (f i)=Sum.elim x (Fin.append old y) i:=by
    cases i with
    | inl i=>exact aeval_C ..
    | inr i=>
      refine Fin.addCases (fun j=>?_) (fun j=>?_) i
      · change g ((Fin.append _ _) (Fin.castAdd b j))=(Fin.append old y) (Fin.castAdd b j)
        rw [Fin.append_left,Fin.append_left];exact aeval_C ..
      · change g ((Fin.append _ _) (Fin.natAdd a j))=(Fin.append old y) (Fin.natAdd a j)
        rw [Fin.append_right,Fin.append_right];exact aeval_X ..
  obtain ⟨i,ind⟩:=ax
  have hh:AlgebraicIndependent ℂ (g ∘ (f ∘ i)):=by
    have eq:g∘(f∘i)=fun j=>Sum.elim x (Fin.append old y) (i j):=funext (fun j=>val _)
    exact eq ▸ ind
  apply algebraicIndependent_iff.mpr
  intro P zero;by_contra nz
  have lo:=(independent_kernel g (f∘i) hh nz zero).cardinalMk_le_trdeg
  have hi:trdeg ℂ T ≤ (a:Cardinal)+1+b:=by
    rw [←trdeg_add_eq ℂ L,MvPolynomial.trdeg_of_isDomain,lift_id,mk_fin]
    exact add_le_add bound le_rfl
  rw [mk_option,mk_fin] at lo
  have contra:=lo.trans hi
  norm_cast at contra;omega

theorem true_leaf_exponentials (L:IntermediateField ℂ Mero.M)(bound:trdeg ℂ L≤(a:Cardinal)+1)
    (x:Fin (a+b)→Mero.M)(old:Fin a→Mero.M)(y:Fin b→Mero.M)
    (incl:∀j,x j∈L)(prior:∀j,old j∈L)(ne:∀j,Fin.append old y j≠0)
    (log:∀j,Mero.D (Fin.append old y j)=Fin.append old y j*Mero.D (x j))
    (ind : ∀ r : Row (a+b), Mero.D (∑ j, (r j : Mero.M) * x j) = 0 → r = 0)
    (j:Fin (a+b))(move:Mero.D (x j)≠0):AlgebraicIndependent L y:=
  over_leaf_field L bound x old y incl prior (Mero.field_ax (h:=0) x _ ne log ind j move)
end EAC.ResultI.Weighted15.Leaf16
end
