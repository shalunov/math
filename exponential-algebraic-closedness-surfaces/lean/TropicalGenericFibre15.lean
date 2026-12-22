module
public import TropicalIntegralDescent15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.StrictCone
variable {n:ℕ} {k F:Type} [Field k] [Field F] [Algebra k F]

abbrev CharacterValue (F:Type) [Field F] (n:ℕ) := Multiplicative (Row n) →* F
def CharacterValue.val (t:CharacterValue F n) (a:Row n) := t (Multiplicative.ofAdd a)
private theorem val_add (t:CharacterValue F n) (a b:Row n) : t.val (a+b)=t.val a*t.val b :=
 t.map_mul _ _
private theorem val_zero (t:CharacterValue F n) : t.val 0=1 := t.map_one
private theorem val_ne (t:CharacterValue F n) (a:Row n) : t.val a≠0 :=
 (Group.isUnit (Multiplicative.ofAdd a)).map t |>.ne_zero
private theorem wt_sub' (a b:Row n) (w:Fin n→ℝ) : wt (a-b) w=wt a w-wt b w := by
  simp [wt,sub_mul,Finset.sum_sub_distrib]
private theorem val_sub (t:CharacterValue F n) (a b:Row n) : t.val (a-b)=t.val a/t.val b := by
  apply (eq_div_iff (val_ne t b)).mpr
  rw [←val_add,sub_add_cancel]

def NegSet (t:CharacterValue F n) (w:Fin n→ℝ) :=
   Set.range (fun a:{a:Row n // wt a w<0}=>t.val a.val)

theorem negSet_mul (t:CharacterValue F n) (w:Fin n→ℝ) : ∀x∈NegSet t w,∀y∈NegSet t w,x*y∈NegSet t w := by
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
  refine ⟨⟨a.val+b.val,?_⟩,val_add t ..⟩
  simpa [wt,add_mul,Finset.sum_add_distrib] using add_neg a.2 b.2

/-- Literal finite Laurent-relation tropicalization at a generic tuple,
with coefficients in exactly k, no absolute primeness assumption. -/
def TropAt (k:Type) [Field k] [Algebra k F] (t:CharacterValue F n) : Set (Fin n→ℝ) :=
  {w|∀m,(a:Fin m→Row n)→Function.Injective a→(c:Fin m→k)→(∀i,c i≠0)→
    (∑i,algebraMap k F (c i)*t.val (a i))=0 → ∀i,∃j,j≠i ∧ wt (a i) w≤wt (a j) w}

theorem tropAt_iff_negative (t:CharacterValue F n) (w:Fin n→ℝ) :
    w∈TropAt k t ↔ (1:F)∉Submodule.span k (NegSet t w) := by
  classical
  constructor
  · intro ht mem
    obtain ⟨f,hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp mem
    let B := ↥f.support
    let J := Unit ⊕ B
    let row : J→Row n := Sum.elim (fun _=>0) (fun u:B=>u.val.val)
    let coeff:J→k:=Sum.elim (fun _=>-1) (fun u:B=>f u.val)
    have nz (q:B):q.val.val≠0:=by
      intro e
      have bad:=q.val.2
      simp [e,wt] at bad
    have ri:Function.Injective row:=by
      rintro (x|x) (y|y) h
      · simp
      · exact (nz y h.symm).elim
      · exact (nz x h).elim
      · exact congrArg Sum.inr (Subtype.ext (Subtype.ext h))
    have cn:∀j,coeff j≠0:=by
      rintro (x|x)
      · simp [coeff]
      · exact Finsupp.mem_support_iff.mp x.2
    have rel:(∑j, algebraMap k F (coeff j)*t.val (row j))=0:=by
      rw [Fintype.sum_sum_type]
      simp only [coeff,row,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,map_neg,map_one,val_zero,mul_one]
      have ee:(∑u:B,algebraMap k F (f u.val)*t.val u.val.val)=1:=by
         rw [Finset.sum_coe_sort f.support (fun u=>algebraMap k F (f u)*t.val u.val)]
         simpa only [Finsupp.sum,Algebra.smul_def] using hf
      rw [ee,neg_add_cancel]
    let e:= (Fintype.equivFin J).symm
    have re:(∑i,algebraMap k F ((coeff∘e) i)*t.val ((row∘e) i))=0:=
      (e.sum_comp (fun j=>algebraMap k F (coeff j)*t.val (row j))).trans rel
    obtain ⟨j,nj,le⟩:=ht _ (row∘e) (ri.comp e.injective) (coeff∘e) (fun i=>cn _) re (e.symm (.inl ()))
    simp only [Function.comp_apply,Equiv.apply_symm_apply] at le
    cases h:e j with
    | inl x => exact nj (e.injective (by simp [h]))
    | inr x =>
      rw [h] at le
      exact (not_le_of_gt x.val.2) (by simpa [row,wt] using le)
  · intro hn
    by_contra neg
    simp only [TropAt,mem_ofPred_eq] at neg
    push Not at neg
    obtain ⟨m,a,_,c,cn,rel,b,peak⟩:=neg
    let S:=Finset.univ.erase b
    let g (i:Fin m):F:=algebraMap k F (c i)*t.val (a i)
    have part:∑ i∈S,g i= -(g b) := eq_neg_of_add_eq_zero_left ((Finset.sum_erase_add _ _ (Finset.mem_univ b)).trans rel)
    have gb:g b≠0 := mul_ne_zero ((map_ne_zero (algebraMap k F)).mpr (cn b)) (val_ne t (a b))
    let N:=Submodule.span k (NegSet t w)
    have ins (i) (hi:i∈S) : g i / (-g b) ∈ N := by
      have exp:wt (a i-a b) w<0:=by rw [wt_sub']; exact sub_neg.mpr (peak i (Finset.mem_erase.mp hi).1)
      have mem:t.val (a i-a b)∈N:=Submodule.subset_span (show t.val (a i-a b)∈NegSet t w from ⟨⟨a i-a b,exp⟩,rfl⟩)
      have eq: g i / (-g b) = (-(c i / c b)) • (t.val (a i-a b)) := by
        rw [val_sub, Algebra.smul_def,map_neg,map_div₀]
        unfold g
        ring
      exact eq ▸ N.smul_mem _ mem
    apply hn
    have total:=N.sum_mem ins
    rw [←Finset.sum_div,part,div_self (neg_ne_zero.mpr gb)] at total
    exact total

theorem tropAt_algebraic_constants (L:IntermediateField k F) (alg:Algebra.IsAlgebraic k L)
    (t:CharacterValue F n) : TropAt L t=TropAt k t := by
  ext w
  rw [tropAt_iff_negative,tropAt_iff_negative,span_one_algebraic_constants L alg _ (negSet_mul t w)]

end EAC.ResultI.StrictCone
end
