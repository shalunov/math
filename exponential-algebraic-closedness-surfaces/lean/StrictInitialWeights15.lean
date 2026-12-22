module
public import StrictMatchedWeights15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP Return14 StrictCone.Freeze15
variable {n d k:ℕ} {B:Set (Vec k)} {J:Type} [Fintype J]
def tailWeight (q:Row (n+1)) (j:Fin n):ℚ:=q j.succ
theorem tail_eval (q:Row (n+1)) (y:Space n):scalarPhase q (negHead y)= -qaxis (tailWeight q) y:=by
  simp [scalarPhase,negHead,Fin.sum_univ_succ,tailWeight,qaxis,Finset.sum_neg_distrib]
theorem profile_scale (q:Row (n+1)) (L:Vec (n+1)) (v:Space n) (c:ℤ) (t:ℝ)
    (eq:(fun j=>(L j).re)=negHead (Real.log t • v)):
    -(scalarPhase q (fun j=>(L j).re)-(c:ℝ)*Real.log t)=Real.log t*(qrow (tailWeight q) v-(-(c:ℚ):ℝ)):=by
  rw [eq,tail_eval,←qrow_apply,map_smul];simp only [smul_eq_mul,Rat.cast_intCast];ring

/-- A single rational tropical weight and a single real residual translation
realize all main and excluded frozen records of the actual family SIMULTANEOUSLY.
No rational witness, identification subsequence, or prior initial is supplied. -/
theorem initial_weights (P:Tropical.Cell (Space n)) (rat:rationalCell P) (v:ℝ→Space n)
    (mem:∀ᶠ t in atTop,v t∈P.carrier) (L:ℝ→Vec (n+1))
    (ee:∀ᶠ t in atTop,(fun j=>(L t j).re)=negHead (Real.log t • v t))
    {τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ} {x p} (C:J→FrozenBank B n τ x p L)
    (lim:Tendsto p atTop (𝓝 x)) (time:∀ᶠ t:ℝ in atTop,p t 0=(t:ℂ)⁻¹):
    ∃w:Fin n→ℚ,(fun i=>(w i:ℝ))∈P.carrier ∧ ∃δ:Space n,∀e i,(C e).data.A i≠0 →
      let D:=tailWeight ((C e).diff i)
      let c:ℚ:= -(C e).slope i
      (((C e).s i≠0) → (∑j,D j*w j)=c ∧
          Tendsto (fun t=>scalarPhase ((C e).diff i) (fun j=>(L t j).re)-((C e).slope i:ℝ)*Real.log t)
            atTop (𝓝 (-qaxis D δ))) ∧
        (((C e).s i=0) → c<(∑j,D j*w j)):=by
  classical
  let I:Type:={a:(e:J)×Fin (C e).data.m//(C a.1).data.A a.2≠0}
  let M (a:I):=tailWeight ((C a.val.1).diff a.val.2)
  let c (a:I):ℚ:= -(C a.val.1).slope a.val.2
  let S (a:I):Prop:=(C a.val.1).s a.val.2≠0
  let gp (a:I) (t:ℝ):=scalarPhase ((C a.val.1).diff a.val.2) (fun j=>(L t j).re)-((C a.val.1).slope a.val.2:ℝ)*Real.log t
  have eq (a:I): (fun t=> -(gp a t))=ᶠ[atTop]fun t=>Real.log t*(qrow (M a) (v t)-(c a:ℝ)) :=
    ee.mono (fun t ht=>by simpa only [gp,M,c,Rat.cast_neg,Rat.cast_intCast,Int.cast_neg] using profile_scale ((C a.val.1).diff a.val.2) (L t) (v t) ((C a.val.1).slope a.val.2) t ht)
  have bank (a:I): (S a→∃z:ℝ,Tendsto (gp a) atTop (𝓝 z)) ∧ (¬S a→Tendsto (gp a) atTop atBot):=by
    have pair:=(C a.val.1).profile lim time a.val.2 a.property
    exact ⟨pair.1,fun neg=>pair.2 (not_ne_iff.mp neg)⟩
  let a (i:I):ℝ:=if h:S i then -((bank i).1 h).choose else 0
  have hl (i:I) (yes:S i):Tendsto (gp i) atTop (𝓝 (-(a i))):=by
    simpa [a,yes] using ((bank i).1 yes).choose_spec
  have good (i:I) (yes:S i):Tendsto (fun t=>Real.log t*(qrow (M i) (v t)-(c i:ℝ))) atTop (𝓝 (a i)):=by
    simpa only [neg_neg] using ((hl i yes).neg.congr' (eq i))
  have bad (i:I) (no:¬S i):Tendsto (fun t=>Real.log t*(qrow (M i) (v t)-(c i:ℝ))) atTop atTop:=
    (tendsto_neg_atTop_iff.mpr ((bank i).2 no)).congr' (eq i)
  obtain ⟨z,mem,ties,losses,δ,trans⟩:=matched_weights P v mem (fun i=>qrow (M i)) (fun i=>(c i:ℝ)) S a good bad
  simp only [qrow_apply] at ties losses trans
  obtain ⟨w,inside,tw,lw⟩:=rational_matched P rat M c S z mem ties losses
  refine ⟨w,inside,δ,fun e i nz=>?_⟩
  let j:I:=⟨⟨e,i⟩,nz⟩
  exact ⟨fun ne=>⟨tw j ne,by rw [show qaxis (tailWeight ((C e).diff i)) δ=a j from (show qaxis (M j) δ=a j from trans j ne)];exact hl j ne⟩,
    fun de=>lw j (fun non=>non de)⟩
end EAC.ResultI.Phase15
end
