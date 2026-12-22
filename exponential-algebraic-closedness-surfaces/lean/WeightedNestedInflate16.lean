module
public import StrictOriginalBlockRecords16
@[expose] public section
noncomputable section
open Set Matrix Cardinal AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {L:Type} [Field L] {k m n:ℕ}

def inflate (e:Fin m↪Fin k):LaurentRing L m→ₐ[L]LaurentRing L k:=coset (selectRows e).vecMulLinear.toAddMonoidHom 1
def pickRows (e:Fin m↪Fin k):Row k→+Row m where
  toFun a:=a∘e
  map_zero':=rfl
  map_add' _ _:=rfl
def shrink (e:Fin m↪Fin k):LaurentRing L k→ₐ[L]LaurentRing L m:=coset (pickRows e) 1
@[simp] theorem inflate_one_term (e:Fin m↪Fin k)(a:Row m)(u:L):
    inflate e (single a u)=single (extendRow e a) u:=by simp [inflate,coset_single,extendRow]
@[simp] theorem shrink_one_term (e:Fin m↪Fin k)(a:Row k)(u:L):
    shrink e (single a u)=single (a∘e) u:=by simp [shrink,coset_single,pickRows]
theorem shrink_inflate (e:Fin m↪Fin k)(F:LaurentRing L m):shrink e (inflate e F)=F:=by
  have rep:(∑a∈F.coeff.support,single a (F.coeff a))=F:=sum_coeff_single F
  conv_lhs=>rw [←rep]
  rw [map_sum,map_sum]
  simp only [inflate_one_term,shrink_one_term,show ∀a,extendRow e a ∘ e=a from fun a=>funext (extend_read e a)]
  exact sum_coeff_single F
theorem subwidth (e:Fin m↪Fin k)(F:LaurentRing L m)(nz:F≠0)(i:Fin k)(out:i∉range e):
    directionalWidth (coordWeight i) (inflate e F)≤0:=by
  have inon:inflate e F≠0:=fun eq=>nz (by rw [←shrink_inflate e F,eq,map_zero])
  have h:=width_of_interval (coordWeight i) inon (l:=0) (u:=0) (fun a ha=>by
    obtain ⟨y,_,rfl⟩:=coset_exponent_lift (selectRows e).vecMulLinear.toAddMonoidHom 1 F (extend_inj e).injOn ha
    change (0:ℝ)≤(extendRow e y i:ℤ) ∧ ((extendRow e y i:ℤ):ℝ)≤0
    rw [extend_supported e y i out];simp)
  simpa using h
theorem homogeneous_factor (e:Fin m↪Fin k)(F:LaurentRing L m)(nz:F≠0)
    {G H:LaurentRing L k}(prod:G*H=inflate e F):
    ∃p:Row k, ∀z∈G.coeff.support, z=p+extendRow e (z∘e):=by
  have hn:inflate e F≠0:=fun eq=>nz (by rw [←shrink_inflate e F,eq,map_zero])
  have gn:G≠0:=left_ne_zero_of_mul (prod ▸ hn)
  have hz:H≠0:=right_ne_zero_of_mul (prod ▸ hn)
  obtain ⟨x,hx⟩:=support_ne gn
  refine ⟨x-extendRow e (x∘e),?_⟩
  intro z h;funext i
  by_cases inr:i∈range e
  · obtain ⟨a,rfl⟩:=inr;simp [extend_read]
  · simp only [Pi.sub_apply,Pi.add_apply,extend_supported e _ i inr,sub_zero,add_zero]
    have W:=subwidth e F nz i inr
    rw [←prod,width_mul _ gn hz] at W
    have zero:directionalWidth (coordWeight i) G≤0:=by linarith [width_nonneg (coordWeight i) hz]
    have le(v v':Row k)(iv:v∈G.coeff.support)(iv':v'∈G.coeff.support):v i≤v' i:=by
      have one:=le_topWeight (coordWeight i) iv;have two:=le_topWeight (-coordWeight i) iv'
      change (v i:ℝ)≤_ at one;change -(v' i:ℝ)≤_ at two
      unfold directionalWidth at zero;exact_mod_cast (show (v i:ℝ)≤v' i by linarith)
    exact le_antisymm (le _ _ h hx) (le _ _ hx h)
theorem compress_homogeneous (e:Fin m↪Fin k)(G:LaurentRing L k)(p:Row k)(h:∀z∈G.coeff.support,z=p+extendRow e (z∘e)):
    G=single p 1*inflate e (shrink e G):=by
  have rep:(∑a∈G.coeff.support,single a (G.coeff a))=G:=sum_coeff_single G
  conv_lhs=>rw [←rep]
  conv_rhs=>rw [←rep,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro z hz
  rw [shrink_one_term,inflate_one_term,single_mul_single,one_mul,←h z hz]
theorem inflate_irreducible (e:Fin m↪Fin k)(F:LaurentRing L m)(ir:Irreducible F):Irreducible (inflate e F):=by
  refine ⟨fun unit=>ir.not_isUnit (shrink_inflate e F ▸ unit.map (shrink e)),?_⟩
  intro G H prod
  have eq: F=(shrink e G)*(shrink e H):=by rw [←map_mul,←prod,shrink_inflate]
  rcases ir.isUnit_or_isUnit eq with g|h
  · left;obtain ⟨p,hp⟩:=homogeneous_factor e F ir.ne_zero prod.symm;rw [compress_homogeneous e G p hp]
    exact (unit_single' _ one_ne_zero).mul (g.map _)
  · right;obtain ⟨p,hp⟩:=homogeneous_factor e F ir.ne_zero ((mul_comm H G).trans prod.symm);rw [compress_homogeneous e H p hp]
    exact (unit_single' _ one_ne_zero).mul (h.map _)
end EAC.ResultI.Weighted15.Block16
end
