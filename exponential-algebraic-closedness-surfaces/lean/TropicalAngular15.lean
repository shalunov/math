module
public import TropicalRelativeSigns15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.StrictCone
variable {n:ℕ}
private def axis (i:Fin n) : Row n := Pi.single i 1
private theorem axis_wt (i:Fin n) (x:Fin n→ℝ):wt (axis i) x=x i:=by
  classical
  simp [wt,axis,Pi.single_apply,ite_mul]
private theorem neg_wt (a:Row n) (x:Fin n→ℝ):wt (-a) x= -wt a x:=by
  simp [wt,←Finset.sum_neg_distrib]
private def threshold (h:Row n) (i:Fin n) (p:ℚ):Row n:=
  fun j=>p.num*h j - (p.den:ℤ)*axis i j
private theorem threshold_wt (h:Row n) (i:Fin n) (p:ℚ) (x:Fin n→ℝ):
    wt (threshold h i p) x=(p.den:ℝ)*((p:ℝ)*wt h x-x i):=by
  have col (a:Row n) (q:ℤ): wt (fun j=>q*a j) x=(q:ℝ)*wt a x:=by
    simp [wt,Finset.mul_sum,mul_assoc]
  have sub (a b:Row n):wt (fun j=>a j-b j) x=wt a x-wt b x:=by simp [wt,sub_mul,Finset.sum_sub_distrib]
  change wt (fun j=>p.num*h j-(p.den:ℤ)*axis i j) x=_
  rw [sub (fun j=>p.num*h j) (fun j=>(p.den:ℤ)*axis i j),col,col,axis_wt,Rat.cast_def]
  push_cast
  field_simp

/-- Strict signs of finitely many integer rows cut out a rational cone
inside any prescribed angular neighborhood of a nonzero direction.
Its scaling coordinate is integral; inequalities retain the rate. -/
theorem angular_bank {w:Fin n→ℝ} (nz:w≠0) (ε:ℝ) (ep:0<ε) :
    ∃h:Row n,0<wt h w ∧ ∃k,∃A:Rows k n,(∀j,wt (A j) w<0) ∧
    ∀x:Fin n→ℝ,∀M:ℝ,0≤M→(∀j,wt (A j) x < -M)→
    let t:=wt h x/wt h w
    M/wt h w<t ∧ ∀i,|x i/t-w i|<ε := by
  classical
  obtain ⟨i,ni⟩ : ∃i,w i≠0:=by contrapose! nz;funext i;exact nz i
  obtain ⟨h,pos⟩:∃h:Row n,0<wt h w:=by
    rcases lt_or_gt_of_ne ni with neg|pos
    · exact ⟨-axis i,by rw [neg_wt,axis_wt];linarith⟩
    · exact ⟨axis i,by rwa [axis_wt]⟩
  let d:=wt h w
  have dp:0<d:=pos
  choose l hl hu using fun i:Fin n=>
    exists_rat_btwn (show (w i-ε)/d < w i/d by apply (div_lt_div_iff_of_pos_right dp).mpr;linarith)
  choose g hg hv using fun i:Fin n=>
    exists_rat_btwn (show w i/d < (w i+ε)/d by apply (div_lt_div_iff_of_pos_right dp).mpr;linarith)
  let J:=Unit ⊕ (Fin n⊕Fin n)
  let j:Fin (Fintype.card J)≃J:=(Fintype.equivFin J).symm
  let b:J→Row n:=Sum.elim (fun _=>-h) (Sum.elim (fun i=>threshold h i (l i)) (fun i=>-threshold h i (g i)))
  refine ⟨h,pos,_,b∘j,?_,?_⟩
  · intro k
    change wt (b (j k)) w<0
    cases j k with
    | inl a => simpa [b,neg_wt] using pos
    | inr a =>
      rcases a with i|i
      · simp only [b,Sum.elim_inr,Sum.elim_inl,threshold_wt]
        exact mul_neg_of_pos_of_neg (by exact_mod_cast (l i).den_pos) (sub_neg.mpr ((lt_div_iff₀ dp).mp (hu i)))
      · simp only [b,Sum.elim_inr,neg_wt,threshold_wt,neg_lt_zero]
        exact mul_pos (by exact_mod_cast (g i).den_pos) (sub_pos.mpr ((div_lt_iff₀ dp).mp (hg i)))
  · intro x M mp bank
    have atj (a:J):wt (b a) x< -M:=by simpa [Function.comp_def] using bank (j.symm a)
    have above:M<wt h x:=by simpa [b,neg_wt] using atj (.inl ())
    let z:=wt h x
    have zp:0<z:=mp.trans_lt above
    refine ⟨(div_lt_div_iff_of_pos_right dp).mpr above,?_⟩
    intro i
    have low:=atj (.inr (.inl i));have high:=atj (.inr (.inr i))
    change wt (threshold h i (l i)) x< -M at low
    change wt (-threshold h i (g i)) x< -M at high
    rw [threshold_wt] at low
    rw [neg_wt,threshold_wt] at high
    have L:(l i:ℝ)*z<x i:=(sub_neg.mp (neg_of_mul_neg_right (lt_of_lt_of_le low (by linarith)) (by exact_mod_cast (l i).den_pos.le)))
    have G:x i<(g i:ℝ)*z:=(sub_pos.mp (pos_of_mul_pos_right (by linarith : 0<(g i).den*((g i:ℝ)*wt h x-x i)) (by exact_mod_cast (g i).den_pos.le)))
    have lo:(w i-ε)/d<x i/z:=(hl i).trans ((lt_div_iff₀ zp).mpr L)
    have hi:x i/z<(w i+ε)/d:=((div_lt_iff₀ zp).mpr G).trans (hv i)
    change |x i/(z/d)-w i|<ε
    rw [div_div_eq_mul_div,show x i*d/z=(x i/z)*d by ring,abs_lt]
    constructor <;> linarith [(lt_div_iff₀ dp).mp hi,(div_lt_iff₀ dp).mp lo]

end EAC.ResultI.StrictCone
end
