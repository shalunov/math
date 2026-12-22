module
public import TropicalPhysicalFibre15
public import ZeroCompile14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.StrictCone
open Count.HP.Uniform.SurfaceSigns
variable {n:ℕ}
abbrev WeightCone (n:ℕ):=Fin n→ℝ
def expRay (w:WeightCone n) (t:ℝ) : Fin n→ℝ:=fun i=>Real.exp (t*w i)
def supportRate (a:Fin n→₀ℕ) (w:WeightCone n):ℝ:=∑ i,(a i:ℝ)*w i

theorem eval_ray (P:MvPolynomial (Fin n) ℝ) (w:WeightCone n) (t:ℝ) :
    eval (expRay w t) P=∑a∈P.support,P.coeff a * Real.exp (t*supportRate a w) := by
  rw [eval_eq']
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  simp only [expRay,←Real.exp_nat_mul,←Real.exp_sum,supportRate,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _=>by ring

private theorem top_sign {J:Type} (S:Finset J) (c f:J→ℝ) (b:J) (hb:b∈S) (nz:c b≠0)
    (domin:∀j∈S,j≠b→f j<f b) :
    ∀ᶠ t:ℝ in atTop,sgn3 (∑j∈S,c j*Real.exp (t*f j))=sgn3 (c b) := by
  classical
  have lim:Tendsto (fun t:ℝ=>∑j∈S,c j*Real.exp (t*(f j-f b))) atTop (𝓝 (c b)):=by
    have term (i) (hi:i∈S):Tendsto (fun t:ℝ=>c i*Real.exp (t*(f i-f b))) atTop (𝓝 (if i=b then c b else 0)):=by
      by_cases h:i=b
      · subst i;simp
      · have l:=Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr (domin _ hi h)))
        simpa only [h,ite_false,mul_zero,Function.comp_def,id_eq] using l.const_mul (c i)
    simpa [hb] using tendsto_finsetSum S term
  have trans (t:ℝ): (∑j∈S,c j*Real.exp (t*(f j-f b)))=
      (∑j∈S,c j*Real.exp (t*f j))/Real.exp (t*f b):=by
    rw [Finset.sum_div];apply Finset.sum_congr rfl;intro j _
    rw [mul_sub,Real.exp_sub,mul_div_assoc]
  rcases lt_or_gt_of_ne nz with h|h
  · filter_upwards [lim.eventually_lt_const h] with t ht
    have negd : (∑j∈S,c j*Real.exp (t*f j))/Real.exp (t*f b)<0 := (trans _).symm ▸ ht
    have negative : (∑j∈S,c j*Real.exp (t*f j))<0 := by simpa using (div_lt_iff₀ (Real.exp_pos _)).mp negd
    simp [sgn3,h,negative]
  · filter_upwards [lim.eventually_const_lt h] with t ht
    have positive:= (div_pos_iff_of_pos_right (Real.exp_pos _)).mp ((trans _).symm ▸ ht)
    simp [sgn3,not_lt.mpr h.le,not_lt.mpr positive.le,ne_of_gt h,ne_of_gt positive]

/-- Two finite rate vectors with the same weak order produce the same
eventual sign, including complete exact cancellation of any tied block. -/
theorem finite_exp_order_sign {I:Type} [Fintype I] (c f g:I→ℝ)
    (ord:∀i j,f i≤f j ↔g i≤g j) :
    ∃s:Fin 3,(∀ᶠ t:ℝ in atTop,sgn3 (∑i,c i*Real.exp (t*f i))=s) ∧
      ∀ᶠ t:ℝ in atTop,sgn3 (∑i,c i*Real.exp (t*g i))=s := by
  classical
  let S:=Finset.univ.image f
  have fs i:f i∈S:=Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  choose r hr using fun x:↥S=>(Finset.mem_image.mp x.2).imp fun i h=>h.2
  let A:I→↥S:=fun i=>⟨f i,fs i⟩
  let G (x:↥S):=g (r x)
  have ga (i):G (A i)=g i:=by
    apply le_antisymm
    · exact (ord _ _).mp (hr (A i)).le
    · exact (ord _ _).mp (hr (A i)).ge
  let w (x:↥S):=∑i,if A i=x then c i else 0
  let T:=Finset.univ.filter fun x:↥S=>w x≠0
  have combine (u:↥S→ℝ) (t:ℝ) : (∑i,c i*Real.exp (t*u (A i)))=∑x∈T,w x*Real.exp (t*u x):=by
    symm
    calc
      _ = ∑x:↥S,w x*Real.exp (t*u x):= by
        apply Finset.sum_subset (Finset.filter_subset ..)
        intro j _ hj
        have : w j=0:=by simpa [T] using hj
        simp [this]
      _ = _ := by
        simp only [w,Finset.sum_mul,ite_mul,zero_mul];rw [Finset.sum_comm]
        apply Finset.sum_congr rfl;intro i _
        simp
  have fsum:=combine (fun x=>x.val)
  have gsum:=combine G
  simp only [ga] at gsum
  rcases T.eq_empty_or_nonempty with h|h
  · refine ⟨sgn3 0,Filter.Eventually.of_forall fun t=>?_,Filter.Eventually.of_forall fun t=>?_⟩
    · rw [show (∑i,c i*Real.exp (t*f i))=_ from fsum t,h,Finset.sum_empty]
    · rw [gsum,h,Finset.sum_empty]
  obtain ⟨b,hb,hm⟩:=T.exists_max_image (fun j=>j.val) h
  have dn (j) (hj:j∈T) (ne:j≠b):j.val<b.val:=lt_of_le_of_ne (hm j hj) (fun e=>ne (Subtype.ext e))
  have gd (j) (hj:j∈T) (ne:j≠b):G j<G b:=by
    rw [lt_iff_not_ge]
    intro bad
    have e: f (r b)≤f (r j):=(ord _ _).mpr bad
    rw [hr,hr] at e
    exact (dn j hj ne).not_ge e
  have nz:= (Finset.mem_filter.mp hb).2
  refine ⟨sgn3 (w b),?_,?_⟩
  · filter_upwards [top_sign T w (fun x=>x.val) b hb nz dn] with t ht;exact (congrArg sgn3 (fsum t)).trans ht
  · filter_upwards [top_sign T w G b hb nz gd] with t ht;exact (congrArg sgn3 (gsum t)).trans ht

end EAC.ResultI.StrictCone
end
