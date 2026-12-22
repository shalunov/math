module
public import WeightedCycleSlot15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n r:ℕ}

theorem antisymmetric_double_sum (c:Fin n→Fin n→ℂ) (flip:∀i j,c i j= -c j i):(∑i,∑j,c i j)=0:=by
  have eq:(∑i,∑j,c i j)=-(∑i,∑j,c i j):=calc
    _=∑i,∑j,-c j i:=Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>flip i j
    _=_:=by simp only [Finset.sum_neg_distrib];rw [Finset.sum_comm]
  linear_combination eq/2

/-- One coefficientwise integration by parts on the actual possibly singular
cycle, against a closed derivative slot. Third derivatives cancel by alternating
the two explicit polynomial projection rows. -/
theorem cycle_ibp_one (t:Bool) {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id (((r+1)+1)+1))
    {π:Vec n→Vec ((r+1)+1)} (cl:CycleClosed S π) (p:Fin r→MvPolynomial (Fin n) ℂ) (q:Fin ((r+1)+1)→MvPolynomial (Fin n) ℂ)
    (u f v:Vec n→ℂ) (us:Smooth u) (fs:Smooth f) (vs:Smooth v) (fc:HasCompactSupport f):
    (∑k,∑i,cycleSlot t S π p q i k (fun y=>derivSlot t i u y*f y*derivSlot t k v y))=
    -(∑k,∑i,cycleSlot t S π p q i k (fun y=>u y*derivSlot t i f y*derivSlot t k v y)):=by
  let L:=cycleSlot t S π p q
  let D:=derivSlot (n:=n) t
  let a:=fun i k y=>D i u y*f y*D k v y
  let b:=fun i k y=>u y*D i f y*D k v y
  let c:=fun i k y=>u y*f y*D i (D k v) y
  have ds (i) {h:Vec n→ℂ} (hsm:Smooth h):Smooth (D i h):=derivSlot_smooth t i hsm
  have ass i k:Smooth (a i k):=((ds i us).mul fs).mul (ds k vs)
  have bs i k:Smooth (b i k):=(us.mul (ds i fs)).mul (ds k vs)
  have cs i k:Smooth (c i k):=(us.mul fs).mul (ds i (ds k vs))
  have ac i k:HasCompactSupport (a i k):=(HasCompactSupport.mul_left (f:=D i u) fc).mul_right
  have bc i k:HasCompactSupport (b i k):=(HasCompactSupport.mul_left (f:=u) (derivSlot_compact t i fc)).mul_right
  have cc i k:HasCompactSupport (c i k):=(HasCompactSupport.mul_left (f:=u) fc).mul_right
  let g:=fun k y=>u y*f y*D k v y
  have d i k:D i (g k)=fun y=>a i k y+b i k y+c i k y:=by
    unfold g;rw [show D=derivSlot t from rfl,derivSlot_mul t i (us.mul fs) (ds k vs),derivSlot_mul t i us fs]
    funext y;dsimp [a,b,c,D];ring
  have dk (k):((∑i,L i k (a i k))+(∑i,L i k (b i k)))+(∑i,L i k (c i k))=0:=by
    have cg:HasCompactSupport (g k):=(HasCompactSupport.mul_left (f:=u) fc).mul_right
    have z:=cycleSlot_closed t cl p q k ((us.mul fs).mul (ds k vs)) cg
    change (∑i,L i k (D i (g k)))=0 at z
    simp_rw [d] at z
    have h (i):L i k (fun y=>a i k y+b i k y+c i k y)=L i k (a i k)+L i k (b i k)+L i k (c i k):=by
      change cycleSlot t S π p q i k _=_
      rw [cycleSlot_add t S pr up π p q i k ((ass i k).add (bs i k)) (cs i k) ((ac i k).add (bc i k)) (cc i k)]
      rw [cycleSlot_add t S pr up π p q i k (ass i k) (bs i k) (ac i k) (bc i k)]
    simpa only [h,Finset.sum_add_distrib] using z
  have sym i k:c i k=c k i:=by funext y;dsimp [c,D];rw [derivSlot_comm t t i k vs]
  have cross:(∑k,∑i,L i k (c i k))=0:=antisymmetric_double_sum _ fun k i=>by
    rw [sym i k];exact cycleSlot_alt t S π p q k i _
  have all:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun k _=>dk k)
  simp only [Finset.sum_add_distrib,Finset.sum_const_zero,cross,add_zero] at all
  exact eq_neg_of_add_eq_zero_left all
end EAC.ResultI.Weighted15
end
