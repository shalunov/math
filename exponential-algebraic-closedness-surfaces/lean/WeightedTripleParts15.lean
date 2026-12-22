module
public import WeightedTripleSlot15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n:ℕ}

theorem three_ibp (t:Bool) {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 4)
    {π:Vec n→Vec 3} (cl:CycleClosed S π) (q:Fin 3→Normal14.BP n)
    (u f v w:Vec n→ℂ) (us:Smooth u) (fs:Smooth f) (vs:Smooth v) (ws:Smooth w) (fc:HasCompactSupport f):
    let D:=derivSlot (n:=n) t
    let L:=fun a i k=>cycleSlot t S π (fun _:Fin 1=>X a) q i k
    (∑a,∑k,∑i,L a i k (fun y=>D i u y*(f y*D a w y)*D k v y))=
    -(∑a,∑k,∑i,L a i k (fun y=>u y*(D i f y*D a w y)*D k v y)):=by
  intro D L
  let F:=fun a y=>f y*D a w y
  let b:=fun a k i y=>u y*(D i f y*D a w y)*D k v y
  let c:=fun a k i y=>u y*(f y*D i (D a w) y)*D k v y
  have ds (i) {g:Vec n→ℂ} (cg:Smooth g):Smooth (D i g):=derivSlot_smooth t i cg
  have qs (a):Smooth (F a):=fs.mul (ds a ws)
  have qh (a):HasCompactSupport (F a):=fc.mul_right
  have bs (a k i):Smooth (b a k i):=(us.mul ((ds i fs).mul (ds a ws))).mul (ds k vs)
  have cs (a k i):Smooth (c a k i):=(us.mul (fs.mul (ds i (ds a ws)))).mul (ds k vs)
  have bc (a k i):HasCompactSupport (b a k i):= ((derivSlot_compact t i fc).mul_right.mul_left).mul_right
  have cc (a k i):HasCompactSupport (c a k i):=fc.mul_right.mul_left.mul_right
  have e (a k i): L a i k (fun y=>u y*D i (F a) y*D k v y)=L a i k (b a k i)+L a i k (c a k i):=by
    change cycleSlot t S π _ q i k _=_;rw [←cycleSlot_add t S pr up π _ q i k (bs a k i) (cs a k i) (bc a k i) (cc a k i)]
    apply congrArg _;funext y
    have eq: D i (F a) y=D i f y*D a w y+f y*D i (D a w) y:=congrFun (derivSlot_mul t i fs (ds a ws)) y
    rw [eq];dsimp [b,c];ring
  have ea (a): (∑k,∑i,L a i k (fun y=>D i u y*(f y*D a w y)*D k v y))=
       -((∑k,∑i,L a i k (b a k i))+(∑k,∑i,L a i k (c a k i))):=by
    have j:=cycle_ibp_one t pr up cl (fun _:Fin 1=>X a) q u (F a) v us (qs a) vs (qh a)
    change _= -(∑k,∑i,L a i k (fun y=>u y*D i (F a) y*D k v y)) at j
    simpa only [e,Finset.sum_add_distrib] using j
  have swap (a k i):L a i k (c a k i)= -L i a k (c i k a):=by
    have eq:c a k i=c i k a:=by funext y;dsimp [c,D];rw [derivSlot_comm t t i a ws]
    rw [eq];exact triSlot_flip t S π q a k i _
  have van:(∑a,∑k,∑i,L a i k (c a k i))=0:=by
    rw [Finset.sum_comm];apply Finset.sum_eq_zero;intro k _
    exact antisymmetric_double_sum _ (fun a i=>swap a k i)
  simp_rw [ea];simp only [Finset.sum_neg_distrib,Finset.sum_add_distrib,van,add_zero,b]
end EAC.ResultI.Weighted15
end
