module
public import WeightedTripleParts15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n:ℕ}
abbrev Slots3 (n:ℕ):=Fin n×Fin n×Fin n
def triAction (S:Set (Vec n)) (π:Vec n→Vec 3) (f F H G:Vec n→ℂ):ℂ:=
  ∑t:Slots3 n,∑s:Slots3 n,cycleCoeff S π (triBank s.2.2 s.2.1 s.1) (triBank t.2.2 t.2.1 t.1)
    (fun y=>leviCoeff s.2.2 t.2.2 F y*(f y*leviCoeff s.1 t.1 H y)*leviCoeff s.2.1 t.2.1 G y)

/-- The third (test) Levi form interchanges with the scalar multiplier on the
actual complex threefold. Only the test is compactly supported. -/
theorem triple_parts {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 4)
    {π:Vec n→Vec 3} (cl:CycleClosed S π) (f F H G:Vec n→ℂ)
    (fs:Smooth f) (Fs:Smooth F) (hs:Smooth H) (gs:Smooth G) (fc:HasCompactSupport f):
    triAction S π f F H G=triAction S π F f H G:=by
  let L:=fun (s t:Slots3 n)=>cycleCoeff S π (triBank s.2.2 s.2.1 s.1) (triBank t.2.2 t.2.1 t.1)
  let T:=fun (f F:Vec n→ℂ) (s t:Slots3 n)=>L s t (fun y=>leviCoeff s.2.2 t.2.2 F y*(f y*leviCoeff s.1 t.1 H y)*leviCoeff s.2.1 t.2.1 G y)
  let B:=fun (s t:Slots3 n)=>L s t (fun y=>db t.2.2 F y*(dz s.2.2 f y*leviCoeff s.1 t.1 H y)*leviCoeff s.2.1 t.2.1 G y)
  have hol (t:Slots3 n):(∑s,T f F s t)= -(∑s,B s t):=by
    have eq:=three_ibp false pr up cl (triBank t.2.2 t.2.1 t.1) (db t.2.2 F) f (db t.2.1 G) (db t.1 H)
       (db_smooth _ Fs) fs (db_smooth _ gs) (db_smooth _ hs) fc
    simp only [Fintype.sum_prod_type];exact eq
  have anti (s:Slots3 n):(∑t,B s t)= -(∑t,T F f s t):=by
    have eq:=three_ibp true pr up cl (triBank s.2.2 s.2.1 s.1) F (dz s.2.2 f) (dz s.2.1 G) (dz s.1 H)
       Fs (dz_smooth _ fs) (dz_smooth _ gs) (dz_smooth _ hs) (compact_dz _ f fc)
    dsimp only [derivSlot,cycleSlot,ite_true] at eq
    simp only [←dzdb_comm _ _ gs,←dzdb_comm _ _ hs,←dzdb_comm _ _ fs] at eq
    let b:=fun t:Slots3 n=>L s t (fun y=>F y*(leviCoeff s.2.2 t.2.2 f y*leviCoeff s.1 t.1 H y)*leviCoeff s.2.1 t.2.1 G y)
    have ex:(∑t,B s t)= -(∑t,b t):=by simp only [Fintype.sum_prod_type];exact eq
    rw [ex];congr 1;apply Finset.sum_congr rfl;intro t _;apply congrArg (L s t);funext y;ring
  change (∑t,∑s,T f F s t)=∑t,∑s,T F f s t
  calc _= -(∑t,∑s,B s t):=by simp_rw [hol];rw [Finset.sum_neg_distrib]
       _= -(∑s,∑t,B s t):=by rw [Finset.sum_comm]
       _=∑s,∑t,T F f s t:=by simp_rw [anti];simp only [Finset.sum_neg_distrib,neg_neg]
       _=_:=Finset.sum_comm
end EAC.ResultI.Weighted15
end
