module
public import WeightedActualDefect15
public import WeightedPhysicalTime15
public import WeightedRealExceptional15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate ContDiff
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- The literal closed simultaneous exposed faces, with a displacement
only in the first block. Finite strata may intersect on their edges. -/
def tieCell (S:Set (Vec n)) (A:I→Vec n→L[ℂ]ℂ) (v:I→ℝ) (B:J→Vec n→L[ℂ]ℂ)
    (i j:I) (k l:J):Set (Vec (n+1)):= {y| tailVec y∈S ∧
      score A v i (tailVec y) (timeIm y)=score A v j (tailVec y) (timeIm y) ∧
      (∀s,score A v s (tailVec y) (timeIm y)≤score A v i (tailVec y) (timeIm y)) ∧
      (B k (tailVec y)).im=(B l (tailVec y)).im ∧ ∀s,(B s (tailVec y)).im≤(B k (tailVec y)).im}
theorem closed_tieCell {S:Set (Vec n)} (cl:IsClosed S) (A:I→Vec n→L[ℂ]ℂ) (v:I→ℝ) (B:J→Vec n→L[ℂ]ℂ)
    (i j:I) (k l:J):IsClosed (tieCell S A v B i j k l):=by
  have ht:Continuous (tailVec (n:=n)):=by unfold tailVec;fun_prop
  have m (s:I):Continuous (fun y:Vec (n+1)=>score A v s (tailVec y) (timeIm y)):=by unfold score;fun_prop
  have f (s:J):Continuous (fun y:Vec (n+1)=>(B s (tailVec y)).im):=by fun_prop
  unfold tieCell
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (cl.preimage ht).inter ((isClosed_eq (m i) (m j)).inter ((isClosed_iInter (fun s=>isClosed_le (m s) (m i))).inter ((isClosed_eq (f k) (f l)).inter (isClosed_iInter (fun s=>isClosed_le (f s) (f k))))))

def departing (S:Set (Vec n)) (A:I→Vec n→L[ℂ]ℂ) (v:I→ℝ) (B:J→Vec n→L[ℂ]ℂ)
    (i j:I) (k l:J):Set (Vec (n+1)):=tieCell S A v B i j k l∩{y|timeIm y≠0}

theorem departing_equation {S:Set (Vec n)} {A:I→Vec n→L[ℂ]ℂ} {v:I→ℝ} {B:J→Vec n→L[ℂ]ℂ}
    {i j:I} {k l:J} {y:Vec (n+1)} (h:y∈tieCell S A v B i j k l):
    ((A i-A j) (tailVec y)).im= -(v i-v j)*timeIm y ∧ ((B k-B l) (tailVec y)).im=0:=by
  obtain ⟨_,eq,_,eq',_⟩:=h
  simp only [score] at eq;simp only [ContinuousLinearMap.sub_apply,Complex.sub_im];constructor <;> nlinarith

/-- Nondominant stratum: every limit approached with nonreal time has
both complex normals zero at real time, even on the singular locus. -/
theorem defective_wall_zero {S:Set (Vec n)} (pr:ClosedPrime S) (A:I→Vec n→L[ℂ]ℂ) (v:I→ℝ) (B:J→Vec n→L[ℂ]ℂ)
    (i j:I) (k l:J) (sp:v i≠v j) (non:∃z∈S,(B k-B l) z≠0) {a b:ℕ} (ap:0<a) (bp:0<b)
    (act:WeightedPairImage S (A i-A j) (B k-B l) a b)
    (bad:¬Dominant S (fun x=>![(A i-A j) x,(B k-B l) x]))
    (y:Vec (n+1)) (lim:y∈closure (departing S A v B i j k l)) (wall:timeIm y=0):
    (A i-A j) (tailVec y)=0 ∧ (B k-B l) (tailVec y)=0:=by
  let g:=A i-A j;let h:=B k-B l
  have cell:=closed_tieCell (StrictCone.prime_usual_closed pr) A v B i j k l
  have real:=closure_minimal inter_subset_left cell lim
  obtain ⟨z,hz⟩:=(closure_nonempty_iff.mp ⟨y,lim⟩)
  have nz:∀u∈departing S A v B i j k l,(g (tailVec u)).im≠0:=by
    intro u hu;rw [(departing_equation hu.1).1];exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr sp)) hu.2
  have gn:∃x∈S,g x≠0:=⟨tailVec z,hz.1.1,fun e=>nz z hz (by rw [e,Complex.zero_im])⟩
  obtain ⟨c,cn,rr⟩:=actual_defective_relation pr (linearPoly g) (linearPoly h) ap (by intro x hx t tn;obtain ⟨z,zs,hg,hh⟩:=act x hx t tn;refine ⟨z,zs,?_,?_⟩ <;> simp only [linearPoly_eval] <;> assumption) (by simpa only [linearPoly_eval] using bad) (by simpa only [linearPoly_eval] using gn) (by simpa only [linearPoly_eval] using non)
  have rel (x) (hx:x∈S):h x^a=c*g x^b:=by simpa using rr x hx
  obtain ⟨δ,dp,bd⟩:=defective_angle_gap a b bp c cn
  have ht:Continuous (tailVec (n:=n)):=by unfold tailVec;fun_prop
  have cont:Continuous (fun u:Vec (n+1)=>g (tailVec u)):=g.continuous.comp ht
  have cls:IsClosed {u:Vec (n+1)|δ*‖g (tailVec u)‖≤|(g (tailVec u)).im|}:=isClosed_le (continuous_const.mul cont.norm) (Complex.continuous_im.comp cont).abs
  have close:=closure_minimal (t:={u:Vec (n+1)|δ*‖g (tailVec u)‖≤|(g (tailVec u)).im|}) (fun u (hu:u∈departing S A v B i j k l)=>bd _ _ (nz u hu) (departing_equation hu.1).2 (rel _ hu.1.1)) cls lim
  change δ*‖g (tailVec y)‖≤|(g (tailVec y)).im| at close
  rw [(departing_equation real).1,wall,mul_zero,abs_zero] at close
  have first:g (tailVec y)=0:=norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right close dp)
  have r:=rel _ real.1
  rw [first,zero_pow bp.ne',mul_zero] at r
  exact ⟨first,eq_zero_of_pow_eq_zero r⟩
end EAC.ResultI.Weighted15.Fan
end
