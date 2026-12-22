module
public import WeightedMixedJet15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
variable {n r:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem mixed_action (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (((r+1)+1)+1))
    (π:Vec n→Vec ((r+1)+1)) (p q:Fin r→Normal14.BP n) (f:Vec n→ℂ) (fc:Continuous f) (fh:HasCompactSupport f)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) {ε δ:ℝ} (ep:0<ε) (dp:0<δ):
    leviAction S π p q f (wall A ε) (wall B δ)=∑c,∑d,∑a,∑b,cycleCoeff S π (mixedBank A B p a b c d) (mixedBank A B q a b c d)
      (fun y=>f y*mixedWeight A B ε δ y a b c d):=by
  let P:=fun (t:Fin n×Fin n×Fin n×Fin n)=>doubleBank t.2.2.2 t.2.2.1 p
  let Q:=fun (t:Fin n×Fin n×Fin n×Fin n)=>doubleBank t.2.1 t.1 q
  let ψ:=fun (t:Fin n×Fin n×Fin n×Fin n) y=>leviCoeff t.2.2.2 t.2.1 (wall A ε) y*f y*leviCoeff t.2.2.1 t.1 (wall B δ) y
  let bP:=fun (s:J×J×I×I)=>mixedBank A B p s.2.2.1 s.2.2.2 s.1 s.2.1
  let bQ:=fun (s:J×J×I×I)=>mixedBank A B q s.2.2.1 s.2.2.2 s.1 s.2.1
  let h:=fun (s:J×J×I×I) y=>f y*mixedWeight A B ε δ y s.2.2.1 s.2.2.2 s.1 s.2.1
  have eq:=cycleCoeff_family S pr up π P Q ψ
    (fun t=>(((leviCoeff_smooth t.2.2.2 t.2.1 (wall_smooth A ε)).continuous.mul fc).mul (leviCoeff_smooth t.2.2.1 t.1 (wall_smooth B δ)).continuous))
    (fun _=>fh.mul_left.mul_right) bP bQ h
    (fun s=>fc.mul (((pairWeight_smooth A ε s.2.2.1 s.2.2.2).continuous.mul (pairWeight_smooth B δ s.1 s.2.1).continuous).div_const _))
    (fun _=>fh.mul_right)
  apply (by simpa only [Fintype.sum_prod_type,leviAction,P,Q,ψ,bP,bQ,h] using eq : _)
  intro g u ag
  have e:=congrArg (fun z:ℂ=>f (g u)*z) (mixed_jet A B ep dp p q g u ag)
  simp only [Fintype.sum_prod_type,coeffForm,P,Q,ψ,bP,bQ,h]
  simp only [Finset.mul_sum] at e
  calc _ = ∑l,∑j,∑k,∑i,f (g u)*(leviCoeff i j (wall A ε) (g u)*leviCoeff k l (wall B δ) (g u)*
      polyDet (doubleBank i k p) g u*conj (polyDet (doubleBank j l q) g u)):=by
         refine Finset.sum_congr rfl fun l _=>Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun k _=>Finset.sum_congr rfl fun i _=>?_;ring
       _=_:=e.trans (Finset.sum_congr rfl fun c _=>Finset.sum_congr rfl fun d _=>Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>by ring)
end EAC.ResultI.Weighted15.Fan
end
