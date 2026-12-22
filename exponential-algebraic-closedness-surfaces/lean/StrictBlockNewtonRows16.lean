module
public import StrictActualBlockDisplay16
public import WeightedExposedRank16
@[expose] public section
noncomputable section
open Set Matrix Cardinal AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n m r:ℕ} {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}

def rationalRow (a:Row m):Fin m→ℚ:=fun j=>(a j:ℚ)

theorem rational_full {L:Type} [Field L] (F:LaurentRing L m) {I:Type} [Fintype I] (e:I≃↥F.coeff.support)
    (full:FullQ (supportDirections F)):Fan.fullSupport (fun i=>rationalRow (e i).val):=by
  let p (i:I):=rationalRow (e i).val
  let S:=Submodule.span ℚ {v|∃a b,v=p b-p a}
  have image {v:Row m}(s:v∈supportDirections F):rationalRow v∈S:=by
    induction s using Submodule.span_induction with
    | mem a ha=>
      obtain ⟨x,hx,y,hy,rfl⟩:=ha
      apply Submodule.subset_span
      refine ⟨e.symm ⟨y,hy⟩,e.symm ⟨x,hx⟩,?_⟩
      funext j;simp [p,rationalRow]
    | zero=>rw [show rationalRow (0:Row m)=0 from funext (fun _=>Int.cast_zero)];exact S.zero_mem
    | add x y _ _ hx hy=>
      have z:rationalRow (x+y)=rationalRow x+rationalRow y:=by funext j;simp [rationalRow]
      rw [z];exact S.add_mem hx hy
    | smul c x _ hx=>
      have z:rationalRow (c • x)=(c:ℚ) • rationalRow x:=by funext j;simp [rationalRow,mul_comm]
      rw [z];exact S.smul_mem _ hx
  have coordinate (i:Fin m):Pi.single i (1:ℚ)∈S:=by
    obtain ⟨z,hz,good⟩:=full (Pi.single i 1)
    have val:=image good
    have eq:rationalRow (z • Pi.single i 1)=(z:ℚ) • Pi.single i 1:=by funext j;by_cases h:j=i <;> simp [rationalRow,Pi.single_apply,h,eq_comm]
    rw [eq] at val
    have iz:(z:ℚ)≠0:=by exact_mod_cast hz
    simpa only [smul_smul,inv_mul_cancel₀ iz,one_smul] using S.smul_mem (z:ℚ)⁻¹ val
  apply top_unique;intro v _
  have e : v=∑i,v i • Pi.single i (1:ℚ):=by funext j;simp [Finset.sum_apply,Pi.single_apply]
  rw [e];exact S.sum_mem fun i _=>S.smul_mem _ (coordinate i)
end EAC.ResultI.Weighted15.Block16
end
