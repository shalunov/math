module
public import WeightedLiveSupport15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal ComplexConjugate ContDiff
namespace EAC.ResultI.Weighted15.Fan
variable {n m:ℕ} {I:Type} {J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
def speedCLM (p:Fin m→ℚ):(Fin m→ℝ)→L[ℝ]ℝ:=∑k,(p k:ℝ) • ContinuousLinearMap.proj k
theorem speedCLM_eval (p:Fin m→ℚ) (u:Fin m→ℝ):speedCLM p u=residueLinear u p:=by
  simp [speedCLM,residueLinear_apply,smul_eq_mul]
theorem speedCLM_inj:Function.Injective (speedCLM (m:=m)):=by
  intro p q h;funext k
  have e:=congrArg (fun L:(Fin m→ℝ)→L[ℝ]ℝ=>L (Pi.single k 1)) h
  simp [speedCLM_eval,residueLinear_apply,Pi.single_apply] at e;exact_mod_cast e

def distinctSpeeds (p:I→Fin m→ℚ) (v:Fin m→ℝ):Prop:=∀i j,p i≠p j→ rowSpeed p v i≠rowSpeed p v j
def speedBad (p:I→Fin m→ℚ) (s:{s:I×I//p s.1≠p s.2}):Submodule ℝ (Fin m→ℝ):=
  LinearMap.ker (speedCLM (p s.1.1)-speedCLM (p s.1.2)).toLinearMap
theorem speedBad_proper (p:I→Fin m→ℚ) (s:{s:I×I//p s.1≠p s.2}):speedBad p s≠⊤:=by
  intro bad;apply s.property;apply speedCLM_inj;ext v
  have hv:v∈speedBad p s:=bad ▸ Submodule.mem_top
  exact sub_eq_zero.mp hv

theorem distinct_of_avoid (p:I→Fin m→ℚ) {v:Fin m→ℝ} (all:∀s,v∉speedBad p s):distinctSpeeds p v:=by
  intro i j nij eq;apply all ⟨(i,j),nij⟩
  change speedCLM (p i) v-speedCLM (p j) v=0;rw [speedCLM_eval,speedCLM_eval,sub_eq_zero];exact eq

/-- The actual support point has simultaneous maximal ties, a nonzero
moving speed and a fixed row that does NOT vanish on the entire surface. -/
theorem physical_hit {S:Set (Vec n)} (e:Fin m→Fin n) (p:I→Fin m→ℚ) (v:Fin m→ℝ) (ds:distinctSpeeds p v)
    (B:J→Vec n→L[ℂ]ℂ) (y:Vec (n+1))
    (hit:y∈contactLocus (cylinder S) (displace (blockRow e p) (rowSpeed p v)) (displace B 0)):
    tailVec y∈S ∧ ∃i j k l, rowSpeed p v i≠rowSpeed p v j ∧ (∃x∈S,(B k-B l) x≠0) ∧
      score (blockRow e p) (rowSpeed p v) i (tailVec y) (y 0).im=score (blockRow e p) (rowSpeed p v) j (tailVec y) (y 0).im ∧
      (∀s,score (blockRow e p) (rowSpeed p v) s (tailVec y) (y 0).im≤score (blockRow e p) (rowSpeed p v) i (tailVec y) (y 0).im) ∧
      (B k (tailVec y)).im=(B l (tailVec y)).im ∧ ∀s,(B s (tailVec y)).im≤(B k (tailVec y)).im:=by
  let A:=blockRow e p;let a:=rowSpeed p v
  let P:=displace A a;let Q:=displace B (0:J→ℝ)
  obtain ⟨xs,h⟩:=hit;obtain ⟨⟨⟨⟨i,j⟩,⟨k,l⟩⟩,hi⟩,ht⟩:=mem_iUnion.mp h
  change pairGap P i j y+pairGap Q k l y=0 at ht
  have hn:=pairGap_nonneg P i j y;have hm:=pairGap_nonneg Q k l y
  obtain ⟨ai,aj⟩:=(pairGap_zero P i j y).mp (by linarith)
  obtain ⟨bk,bl⟩:=(pairGap_zero Q k l y).mp (by linarith)
  have old (r:I):(P r y).im=score A a r (tailVec y) (y 0).im:=by nth_rw 1 [←timePair_tail y];exact score_displace A a r .. 
  have fixedr (r:J) (z:Vec (n+1)):Q r z=B r (tailVec z):=by change B r (tailVec z)+(0:ℂ)*z 0=B r (tailVec z);simp
  obtain ⟨⟨z,_,az⟩,w,ws,bw⟩:=hi
  have pn:p i≠p j:=by
    intro h;apply az
    have ba:A i=A j:=by dsimp [A,blockRow];rw [h]
    have bs:a i=a j:=by dsimp [a,rowSpeed];rw [h]
    change A i (tailVec z)+(a i:ℂ)*z 0=A j (tailVec z)+(a j:ℂ)*z 0;rw [ba,bs]
  have non:(B k-B l) (tailVec w)≠0:=by
    change B k (tailVec w)-B l (tailVec w)≠0
    apply sub_ne_zero.mpr
    rw [←fixedr,←fixedr];exact bw
  refine ⟨xs,i,j,k,l,ds i j pn,⟨tailVec w,ws,non⟩,?_,?_,?_,?_⟩
  · rw [←old,←old,ai,aj]
  · intro s;rw [←old,←old,ai];exact le_scoreMax P s y
  · rw [←fixedr,←fixedr,bk,bl]
  · intro s;rw [←fixedr,←fixedr,bk];exact le_scoreMax Q s y
end EAC.ResultI.Weighted15.Fan
end
