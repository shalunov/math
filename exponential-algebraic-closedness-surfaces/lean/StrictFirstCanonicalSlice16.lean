module
public import StrictFirstAllSlopes16
public import ECCountActualClockRead16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Spread Wronskian16 Count.HP.Path.Relative.Slab Block16
variable {n k:ℕ}{V:Set (Point n)}(w:WeightedContact V)(c:ℂ)(z:Vec 3)
def atom (h:Ring w)(s:ℂ):ℂ:=clockRead _ h (z 0) (jointPhysical w (line c z s))
def phase (B:Rows k n)(r:Row k)(s:ℂ):ℂ:=lin (rowBlock B r) (jointPhysical w (line c z s))
variable [(coordIdeal (addClosure V)).IsPrime]
def physicalValue (B:Rows k n)(P:LaurentRing (Jfield V) k)(s:ℂ):ℂ:=
  ∑r∈P.coeff.support,let h:=Qread w (P.coeff r);atom w c z h.num s/atom w c z h.den s*Complex.exp (phase w c z B r s)
theorem PlaneArc.read_all (j:PlaneArc w c z):
    ∀ᶠs in 𝓝 (0:ℂ),(∀h:Ring w,j.η s h=atom w c z h s)∧(∀B:Rows k n,∀r:Row k,j.η s (regRow _ (rowBlock B r))=phase w c z B r s):=by
  filter_upwards [j.physical] with s h;obtain ⟨mem,eq⟩:=h;rw [eq]
  constructor
  · intro f;exact (clockRead_at _ _ _ _ mem).symm
  · intro B r;change pointTime _ _ mem _ (C (Ideal.Quotient.mk _ (rowPolynomial _)))=_
    rw [pointTime_C];change MvPolynomial.aeval _ (rowPolynomial _)=_;rw [MvPolynomial.aeval_eq_eval,eval_row];rfl
theorem PlaneArc.physical_value (j:PlaneArc w c z)(B:Rows k n)(P:LaurentRing (Jfield V) k):
    valOn w c B P ⟨z,j⟩=ᶠ[𝓝 (0:ℂ)]physicalValue w c z B P:=by
  filter_upwards [j.read_all w c z (k:=k)] with s h
  apply Finset.sum_congr rfl;intro r _;change j.η s _ / j.η s _ *Complex.exp (j.η s _) = _
  rw [h.1,h.1,h.2 B r]
end EAC.ResultI.Weighted15.Leaf16.First
end
