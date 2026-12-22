module
public import WeightedCycleParts15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n r:ℕ}
def leviCoeff (i j:Fin n) (f:Vec n→ℂ):Vec n→ℂ:=dz i (db j f)
def leviAction (S:Set (Vec n)) (π:Vec n→Vec ((r+1)+1)) (p q:Fin r→MvPolynomial (Fin n) ℂ) (f H G:Vec n→ℂ):ℂ:=
  ∑l,∑j,∑k,∑i,cycleCoeff S π (doubleBank i k p) (doubleBank j l q) (fun y=>leviCoeff i j H y*f y*leviCoeff k l G y)

theorem swap_blocks {I J:Type*} [Fintype I] [Fintype J] (h:I→I→J→J→ℂ):
    (∑a,∑b,∑c,∑d,h a b c d)=∑c,∑d,∑a,∑b,h a b c d:=by
  let f:=fun (x:I×I) (y:J×J)=>h x.1 x.2 y.1 y.2
  simpa only [Fintype.sum_prod_type,f] using (Finset.sum_comm (f:=f) (s:=Finset.univ) (t:=Finset.univ))

/-- Twice integration by parts, for an actual singular algebraic integration
cycle. Residual polynomial differential banks are arbitrary; in dimension 3
they give the coefficient currents of the displaced graph. Neither potential
need have compact support. -/
theorem leviAction_parts {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id (((r+1)+1)+1))
    {π:Vec n→Vec ((r+1)+1)} (cl:CycleClosed S π) (p q:Fin r→MvPolynomial (Fin n) ℂ)
    (f H G:Vec n→ℂ) (fs:Smooth f) (hs:Smooth H) (gs:Smooth G) (fc:HasCompactSupport f):
    leviAction S π p q f H G=leviAction S π p q H f G:=by
  let L:=fun i k j l=>cycleCoeff S π (doubleBank i k p) (doubleBank j l q)
  let J:=fun l j k i=>L i k j l (fun y=>db j H y*dz i f y*leviCoeff k l G y)
  have part₁ (l j:Fin n):
      (∑k,∑i,L i k j l (fun y=>leviCoeff i j H y*f y*leviCoeff k l G y))= -(∑k,∑i,J l j k i):=
    cycle_ibp_one false pr up cl p (doubleBank j l q) (db j H) f (db l G) (db_smooth _ hs) fs (db_smooth _ gs) fc
  have part₂ (k i:Fin n):
      (∑l,∑j,J l j k i)= -(∑l,∑j,L i k j l (fun y=>H y*leviCoeff i j f y*leviCoeff k l G y)):=by
    have h:=cycle_ibp_one true pr up cl q (doubleBank i k p) H (dz i f) (dz k G) hs (dz_smooth _ fs) (dz_smooth _ gs) (compact_dz _ _ fc)
    change (∑l,∑j,L i k j l (fun y=>db j H y*dz i f y*db l (dz k G) y))= -(∑l,∑j,L i k j l (fun y=>H y*db j (dz i f) y*db l (dz k G) y)) at h
    simpa only [←dzdb_comm _ _ gs,←dzdb_comm _ _ fs,J,leviCoeff] using h
  unfold leviAction
  change (∑l,∑j,∑k,∑i,L i k j l (fun y=>leviCoeff i j H y*f y*leviCoeff k l G y))=_
  simp_rw [part₁]
  simp only [Finset.sum_neg_distrib];rw [swap_blocks J]
  simp_rw [part₂];simp only [Finset.sum_neg_distrib,neg_neg]
  rw [swap_blocks];congr 1;ext l;congr 1;ext j;congr 1;ext k;congr 1;ext i
  apply congrArg _;funext y;ring
end EAC.ResultI.Weighted15
end
