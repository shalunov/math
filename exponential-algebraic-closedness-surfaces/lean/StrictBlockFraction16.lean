module
public import RelativeOriginalSupport14
public import Contact
@[expose] public section
noncomputable section
open Set MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
variable {n m:ℕ} {K:Type} [Field K] [Algebra ℂ K] {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}

/-- The genuinely same support survives clearing all coefficients by one
nonzero denominator from the field of earlier coordinates. -/
theorem clear_block_field {ι J:Type} [Fintype J] (b:Point n→ι→ℂ)
    (f:J→IntermediateField.adjoin ℂ (ran q b)):
    ∃d:K,d≠0 ∧∃c:J→(ι→ℂ)→ℂ,(∀i,Poly (c i)) ∧ ∀i,q (fun p=>c i (b p))=d*(f i:K):=by
  let A:=Algebra.adjoin ℂ (ran q b)
  have each (i:J):∃s:A,s≠0 ∧ (s:K)*(f i:K)∈A:=by
    by_cases h:(f i:K)=0
    · exact ⟨1,one_ne_zero,by simp [h]⟩
    obtain ⟨r,hr,s,hs,he⟩:=IntermediateField.mem_adjoin_iff_div.mp (f i).property
    have ne:s≠0:=fun z=>h (by rw [he,z,div_zero])
    exact ⟨⟨s,hs⟩,fun e=>ne (congrArg Subtype.val e),by change s*(f i:K)∈A;rw [he,mul_div_cancel₀ _ ne];exact hr⟩
  choose s nz sm using each
  let d:A:=∏i,s i
  have good (i:J):(d:K)*(f i:K)∈A:=by
    obtain ⟨v,e⟩:=Finset.dvd_prod_of_mem s (Finset.mem_univ i)
    change ((∏i,s i):A).val*(f i:K)∈A
    rw [e,Subalgebra.coe_mul,mul_right_comm];exact A.mul_mem (sm i) v.property
  choose c pc ec using fun i=>generated_rep (F:=b) (good i)
  exact ⟨d,fun h=>Finset.prod_ne_zero_iff.mpr (fun i _=>nz i) (Subtype.ext h : d=0),c,pc,ec⟩

theorem generic_sum_chi (hc:ClosedG V) (hq:Generic V q)(r:Rows m n)(c:Fin m→(Coord n→ℂ)→ℂ)(pc:∀i,Poly (c i))
    (eq:q (fun p=>∑i,c i (coords p)*chi (r i) p.2)=0):
    ∀p∈V,∑i,c i (coords p)*chi (r i) p.2=0:=by
  let R:=Count.HP.Path.Relative.combined (1:Rows n n) r
  let old (v:Coord (n+m)→ℂ):Coord n→ℂ:=Sum.elim (fun i=>v (.inl (finSumFinEquiv (.inl i)))) (fun i=>v (.inr (finSumFinEquiv (.inl i))))
  let F (v:Coord (n+m)→ℂ):=∑i,c i (old v)*v (.inr (finSumFinEquiv (.inr i)))
  have poly:Poly F:=Poly.finsum Finset.univ _ (fun i=>((pc i).comp _ (fun j=>by cases j with | inl j=>exact .x _ | inr j=>exact .x _)).mul (.x _))
  have back (p:Point n)(t:Torus p.2):old (coords (pairMap R p))=coords p:=by
    funext i;cases i with
    | inl j=>change lin (R (finSumFinEquiv (.inl j))) p.1=p.1 j
             rw [show R (finSumFinEquiv (.inl j))=(1:Rows n n) j from Count.HP.Path.Relative.combined_left ..];exact congrFun (add_one p.1) j
    | inr j=>change chi (R (finSumFinEquiv (.inl j))) p.2=p.2 j
             rw [show R (finSumFinEquiv (.inl j))=(1:Rows n n) j from Count.HP.Path.Relative.combined_left ..];exact congrFun (mon_one p.2) j
  have read (p:Point n)(t:Torus p.2):F (coords (pairMap R p))=∑i,c i (coords p)*chi (r i) p.2:=by
    unfold F;rw [back p t];apply Finset.sum_congr rfl;intro i _
    change _*chi (R (finSumFinEquiv (.inr i))) p.2=_
    rw [show R (finSumFinEquiv (.inr i))=r i from Count.HP.Path.Relative.combined_right ..]
  have main:=q_project hc hq R poly ((q_zero hq (fun p hp=>read p (hc.1 p hp))).trans eq)
  exact fun p hp=>(read p (hc.1 p hp)).symm.trans (main p hp)
end EAC.ResultI.Weighted15.Block16
end
