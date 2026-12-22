module
public import ResidueRelations14
@[expose] public section
noncomputable section
open Set Matrix AddMonoidAlgebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
open Slab
variable {n k r m : ℕ} {L : Type} [Field L] [Algebra ℂ L]

def phase (C : Rows m n) (b : Vec n) : Multiplicative (RowZ m) →* Lˣ where
  toFun a := Units.mk0 (algebraMap ℂ L (Complex.exp (lin (a.toAdd ᵥ* C) b)))
    ((map_ne_zero _).mpr (Complex.exp_ne_zero _))
  map_one' := by ext; simp [lin]
  map_mul' a d := by
    apply Units.ext
    change algebraMap ℂ L (Complex.exp (lin ((a.toAdd+d.toAdd) ᵥ* C) b)) = _ * _
    simp [Matrix.add_vecMul,lin,add_mul,Finset.sum_add_distrib,Complex.exp_add]

def rawResidue (B : Rows n k) (D₀ : Rows n m) (u : Vec k) (z : Fin n → L) : Coord n → LaurentRing L m :=
  Sum.elim (fun i => algebraMap L _ (z i))
    (fun i => single (D₀ i) (algebraMap ℂ L (Complex.exp (lin (B i) u))))

theorem slow_phase (A : Rows k n) (B : Rows n k) (C : Rows m n) (D₀ : Rows n m)
    (u : Vec k) (b : Vec n) (block : B*A+D₀*C=1) (ab : addMap A b = u) (i : Fin n) :
    lin (B i) u + lin ((D₀ i) ᵥ* C) b = b i := by
  rw [← ab,show lin (B i) (addMap A b)=lin ((B*A) i) b from (congrFun (add_comp B A b) i).symm]
  change lin ((B*A) i) b + lin ((D₀*C) i) b = b i
  calc
    _ = lin ((B*A+D₀*C) i) b := by simp [lin,Matrix.add_apply,add_mul,Finset.sum_add_distrib]
    _ = b i := by rw [block]; exact congrFun (add_one b) i

theorem coset_raw {z : Fin n → L} {x : Fin r → L} {D : Rows n r} {S : Rows r n} {b : Vec n}
    (h : ResidueSplit z x D S b) (A : Rows k n) (B : Rows n k) (C : Rows m n) (D₀ : Rows n m)
    (u : Vec k) (block : B*A+D₀*C=1) (ad : A*D=0) (ab : addMap A b = u)
    (Q : MvPolynomial (Coord n) ℂ) :
    coset (cosetRows C D) (phase C b) (aeval (rawResidue B D₀ u z) Q) = aeval (restoreModel D b x) Q := by
  let f := coset (cosetRows C D) (phase (L := L) C b)
  change f.restrictScalars ℂ (aeval _ _) = _
  rw [MvPolynomial.comp_aeval_apply]
  congr 2
  funext j
  cases j with
  | inl i =>
    change f (algebraMap L _ (z i)) = _
    rw [f.commutes,← h.rep i]
    rfl
  | inr i =>
    change coset _ _ (AddMonoidAlgebra.single _ _) = AddMonoidAlgebra.single (D i) _
    rw [coset_single]
    have erow : cosetRows C D (D₀ i) = D i := congrFun (fast_left A B C D₀ block ad) i
    rw [erow]
    congr 1
    change algebraMap ℂ L (Complex.exp (lin (B i) u)) * algebraMap ℂ L (Complex.exp (lin ((D₀ i) ᵥ* C) b)) = _
    rw [← map_mul,← Complex.exp_add,slow_phase A B C D₀ u b block ab i]

end EAC.ResultI.Count.HP.Path.Relative
end
