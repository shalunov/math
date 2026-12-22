module
public import WeightedParameterContact16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Fan
open Normal14 Return14 StrictCone StrictCone.Freeze15
variable {n m:ℕ} {I:Type} [Fintype I] [Nonempty I]
def supportRows (e:Fin m↪Fin n)(v:I→Row n)(i:I)(s:Fin m):ℚ:=v i (e s)
theorem blockRow_eq_rows {s:Set (Fin n)} (e:Fin m↪Fin n)(eq:range e=s)(v:I→Row n)(sub:∀i,Supported s (v i)):
    blockRow e (supportRows e v)=rowFormC∘v:=by
  funext i;apply ContinuousLinearMap.ext;intro x
  let f:=fun j:Fin n=>(v i j:ℂ)*x j
  change blockRow e (supportRows e v) i x=rowFormC (v i) x
  rw [rowFormC_eq];simp only [blockRow,supportRows, _root_.sum_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,Rat.cast_intCast]
  change (∑j:Fin m,f (e j))=∑j:Fin n,f j
  rw [←Finset.sum_map]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ notin
  have out:j∉s:=by rintro h;rw [←eq] at h;obtain ⟨k,rfl⟩:=h;exact notin (Finset.mem_map.mpr ⟨k,Finset.mem_univ _,rfl⟩)
  simp [f,sub i j out]
def supportEmb (s:Set (Fin n)):Fin (Fintype.card s)↪Fin n:=(Fintype.equivFin s).symm.toEmbedding.trans (Function.Embedding.subtype _)
theorem supportEmb_range (s:Set (Fin n)):range (supportEmb s)=s:=by
  ext j;constructor
  · rintro ⟨k,rfl⟩;exact ((Fintype.equivFin s).symm k).property
  · intro h;refine ⟨(Fintype.equivFin s) ⟨j,h⟩,?_⟩;simp [supportEmb]
end EAC.ResultI.Weighted15.Fan
end
