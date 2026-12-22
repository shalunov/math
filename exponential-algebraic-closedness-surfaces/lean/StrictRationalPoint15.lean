module
public import StrictTiedCell15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP
/-- One net of rational linear evaluations approximates the identity on every
real entry, but preserves EVERY rational linear relation exactly at every stage. -/
theorem rational_evaluations : ∃ f:ℕ→ℝ→ₗ[ℚ]ℚ, ∀x:ℝ,Tendsto (fun k=>(f k x:ℝ)) atTop (𝓝 x):=by
  classical
  let b:=Module.Free.chooseBasis ℚ ℝ
  choose g _ _ h using fun i=>Real.exists_seq_rat_strictMono_tendsto (b i)
  let f (k:ℕ):ℝ→ₗ[ℚ]ℚ:=b.constr ℚ (fun i=>g i k)
  refine ⟨f,fun x=>?_⟩
  have lim:Tendsto (fun k=> ∑ i∈(b.repr x).support,((b.repr x i:ℚ):ℝ)*(g i k:ℝ)) atTop
      (𝓝 (∑ i∈(b.repr x).support,((b.repr x i:ℚ):ℝ)*b i)):=
    tendsto_finsetSum _ (fun i _=>tendsto_const_nhds.mul (h i))
  have ee:(∑ i∈(b.repr x).support,((b.repr x i:ℚ):ℝ)*b i)=x:=by
    simpa [Finsupp.linearCombination_apply,Finsupp.sum,Rat.smul_def] using b.linearCombination_repr x
  rw [ee] at lim
  simpa [f,Module.Basis.constr_apply,Finsupp.sum] using lim

/-- Rational affine half-spaces, including exact equalities, admit simultaneous
rational points approaching ANY chosen real point without crossing a boundary
that contains that point. No interior-in-the-ambient-space assumption. -/
theorem rational_affine_signs {n:ℕ} {J:Type} [Fintype J] (M:J→Fin n→ℚ) (d:J→ℚ) (x:Space n):
    ∃r:ℕ→Fin n→ℚ,Tendsto (fun k i=>(r k i:ℝ)) atTop (𝓝 x) ∧
      ∀ᶠ k in atTop,∀j,(((∑i,M j i*r k i)-d j < 0) ↔ ((∑i,(M j i:ℝ)*x i)-(d j:ℝ))<0) ∧
          (((∑i,M j i*r k i)-d j = 0) ↔ ((∑i,(M j i:ℝ)*x i)-(d j:ℝ))=0):=by
  classical
  obtain ⟨f,hf⟩:=rational_evaluations
  let r (k:ℕ) (i:Fin n):ℚ:= f k (x i)/f k 1
  have lim:Tendsto (fun k i=>(r k i:ℝ)) atTop (𝓝 x):=tendsto_pi_nhds.mpr fun i=>by
    simpa [r,Pi.div_def] using (hf (x i)).div (hf 1) (by norm_num : (1:ℝ)≠0)
  refine ⟨r,lim,eventually_all.mpr fun j=>?_⟩
  let a:ℝ:=(∑i,(M j i:ℝ)*x i)-(d j:ℝ)
  have eq (k):f k a=(∑i,M j i*f k (x i))-d j*f k 1:=by
    have cx (c:ℚ) (z:ℝ):f k ((c:ℝ)*z)=c*f k z:=by
      simpa [Rat.smul_def] using (f k).map_smul c z
    simp only [a,map_sub,map_sum,cx,show f k (d j:ℝ)=d j*f k 1 by simpa using cx (d j) 1]
  have one:∀ᶠ k in atTop,0<f k 1:=by
    filter_upwards [(hf 1).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with k hk;exact_mod_cast hk
  have idn:∀ᶠ k in atTop,(∑i,M j i*r k i)-d j=f k a/f k 1:=by
    filter_upwards [one] with k pos
    rw [eq,sub_div,Finset.sum_div,show d j*f k 1/f k 1=d j by field_simp]
    simp [r,mul_div_assoc]
  rcases lt_trichotomy a 0 with neg|zero|pos
  · have e:∀ᶠ k in atTop,f k a<0:=by
      filter_upwards [(hf a).eventually (gt_mem_nhds neg)] with k hk;exact_mod_cast hk
    filter_upwards [one,idn,e] with k hp he hn
    change (_<0 ↔ a<0) ∧ (_=0 ↔ a=0)
    simp [he,div_neg_of_neg_of_pos hn hp,neg,neg.ne,div_ne_zero hn.ne hp.ne']
  · filter_upwards [idn] with k he
    change (_<0 ↔ a<0) ∧ (_=0 ↔ a=0)
    simp [he,zero]
  · have e:∀ᶠ k in atTop,0<f k a:=by
      filter_upwards [(hf a).eventually (lt_mem_nhds pos)] with k hk;exact_mod_cast hk
    filter_upwards [one,idn,e] with k hp he hn
    change (_<0 ↔ a<0) ∧ (_=0 ↔ a=0)
    simp [he,not_lt_of_gt (div_pos hn hp),not_lt_of_gt pos,pos.ne',div_ne_zero hn.ne' hp.ne']
end EAC.ResultI.Phase15
end
