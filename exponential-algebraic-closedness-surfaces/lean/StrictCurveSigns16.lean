module
public import StrictRationalPoint15
public import StrictAtlasOrderSpan16
public import StrictCharacterSections14
@[expose] public section
noncomputable section
open Set Filter Topology Metric Matrix
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas
variable {n:ℕ} {I:Type} [Fintype I]
def pairing (v w:Space n):ℝ:=∑j,v j*w j
theorem integer_matching_signs (A:I→Row n) (v:Space n):∃b:Row n,∀i,
    (wt b (fun j=>(A i j:ℝ))<0 ↔ pairing v (fun j=>(A i j:ℝ))<0) ∧
    (wt b (fun j=>(A i j:ℝ))=0 ↔ pairing v (fun j=>(A i j:ℝ))=0):=by
  classical
  let M (i:I)(j:Fin n):ℚ:=A i j
  obtain ⟨t,_,matchSign⟩:=rational_affine_signs M (fun _=>0) v
  obtain ⟨k,hk⟩:=matchSign.exists
  obtain ⟨e,div⟩:=IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) (t k)
  choose u hu using div
  have en:(e:ℤ)≠0:=nonZeroDivisors.ne_zero e.2
  have den (j:Fin n):(u j:ℚ)=(e:ℤ)*t k j:=by simpa [zsmul_eq_mul] using hu j
  let b:Row n:=fun j=>(e:ℤ)*u j
  have formula (i):wt b (fun j=>(A i j:ℝ))=((e:ℤ):ℝ)^2*((∑j,M i j*t k j:ℚ):ℝ):=by
    simp only [b,wt,Rat.cast_sum,Rat.cast_mul,Int.cast_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _
    have he:=congrArg (fun q:ℚ=>(q:ℝ)) (den j)
    push_cast at he;rw [he];dsimp [M];push_cast;ring
  refine ⟨b,fun i=>?_⟩
  have h:=hk i
  have ep:0<((e:ℤ):ℝ)^2:=sq_pos_of_ne_zero (by exact_mod_cast en)
  have p:pairing v (fun j=>(A i j:ℝ))=∑j,(M i j:ℝ)*v j:=by
    dsimp [pairing,M];push_cast;apply Finset.sum_congr rfl;intro j _;ring
  rw [formula,p]
  let x:ℚ:=∑j,M i j*t k j
  let y:ℝ:=∑j,(M i j:ℝ)*v j
  change (((e:ℤ):ℝ)^2*(x:ℝ)<0 ↔ y<0) ∧ (((e:ℤ):ℝ)^2*(x:ℝ)=0 ↔ y=0)
  have hh:(x<0 ↔ y<0)∧(x=0 ↔ y=0):=by simpa only [sub_zero,Rat.cast_zero] using h
  have hx:((e:ℤ):ℝ)^2*(x:ℝ)<0 ↔ (x:ℝ)<0:=by
    constructor
    · intro m;by_contra! z;exact (not_lt_of_ge (mul_nonneg ep.le z)) m
    · exact fun h=>mul_neg_of_pos_of_neg ep h
  rw [hx,mul_eq_zero,or_iff_right (ne_of_gt ep)]
  exact ⟨(Rat.cast_lt_zero).trans hh.1,(Rat.cast_eq_zero).trans hh.2⟩
end EAC.ResultI.Phase15
end
