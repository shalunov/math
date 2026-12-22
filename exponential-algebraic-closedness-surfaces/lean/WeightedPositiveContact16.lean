module
public import StrictRawValuationContact16
public import ProjectiveSlowCoefficients15
@[expose] public section
noncomputable section
open Set Algebra Cardinal IsLocalRing IsDiscreteValuationRing
open scoped Classical
namespace EAC.ResultI.Pivot15
open Weighted15 Weighted15.Block16 Return14 Gauss StrictInitial Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n m:ℕ} {V W:Set (Point n)} {X:Set (Vec n)} {R:Point n→Prop}
    {q:(Point n→ℂ)→ₐ[ℂ]K}
variable {D:Type} [CommRing D] [IsDomain D] [Algebra ℂ D] [IsDiscreteValuationRing D]
private theorem sum_quotient {T L:Type} [CommRing T] [Field L] (g:T→+*L)(r:Fin n→ℤ)(u:Fin n→T)(s:T):
    (∑j,(r j:L)*(g (u j)/g s))=g (∑j,(r j:T)*u j)/g s:=by
  simp only [map_sum,map_mul,map_intCast,Finset.sum_div,mul_div_assoc]
def bank_rank {D:Type} [CommRing D] [IsDomain D] [Algebra ℂ D] [IsDiscreteValuationRing D]
    (k l:ℕ)(s:Fin m→D)(f:Fin n→D)(x y:(cut D).ResidueField)
    (hx:x∈range (dilation k∘s)∪range (dilation l∘f))(hy:y∈range (dilation k∘s)∪range (dilation l∘f))
    (ai:AlgebraicIndependent ℂ (![x,y]:Fin 2→(cut D).ResidueField)):
    (2:Cardinal)≤trdeg ℂ (adjoin ℂ (range (dilation k∘s)∪range (dilation l∘f))):=by
  let A:=adjoin ℂ (range (dilation k∘s)∪range (dilation l∘f))
  let z:Fin 2→A:=![⟨x,Algebra.subset_adjoin hx⟩,⟨y,Algebra.subset_adjoin hy⟩]
  have id:A.val ∘ z=![x,y]:=by funext i;fin_cases i <;>rfl
  have ind:AlgebraicIndependent ℂ z:=AlgebraicIndependent.of_comp A.val (id ▸ ai)
  simpa using ind.cardinalMk_le_trdeg


theorem peak_positive_case (hq:Generic V q)(sf:Surface V)(st:Strict V)(M:FiberModel V R W)
    (B:Rows m n)(bs:Sat B)(fd:DefRows W X B)(mini:∀r, r < m → ∀C:Rows r n,¬DefRows W X C)
    (f:CoordRing (addClosure V)→ₐ[ℂ]FractionRing D)(fi:Function.Injective f)(deg:trdeg ℂ D≤2)
    (s:D)(u:Fin n→D)(co:∀i,f (variableAt _ i)=algebraMap D _ (u i)/algebraMap D _ s)
    (a b:Fin n)(unit:u a=1)(tr:Transcendental ℂ (residue D (u b)/residue D (u a)))
    (l:ℕ)(lp:0<l)(sl:addVal D s=l)(van:∀i,residue D (∑j,(B i j:D)*u j)=0)
    (polar:¬∀i,s∣∑j,(B i j:D)*u j):∃h:WeightedContact V,h.onBase:=by
  let g:=algebraMap D (FractionRing D)
  let row:=fun i=>∑j,(B i j:D)*u j
  have cr (i):intRow (f∘variableAt _) (B i)=g (row i)/g s:=by
    rw [intRow_eq]
    change (∑j,(B i j:FractionRing D)*f (variableAt _ j))=_
    calc
      _ = ∑j,(B i j:FractionRing D)*(g (u j)/g s):=Finset.sum_congr rfl fun j _=>congrArg ((B i j:FractionRing D)*·) (co j)
      _ = _:=sum_quotient g (B i) u s
  obtain ⟨π,ir⟩:=exists_irreducible D
  obtain ⟨k,kp,kl,c,d,fast,slow,cn,mv,j,dn⟩:=coefficients π ir s l sl u a b unit tr row van polar
  refine from_raw_valuation hq sf st M B bs fd mini f fi π ir deg k l kp kl c d ?_ ?_ ⟨a,cn⟩ ⟨j,dn⟩ ?_
  · intro i;change g (c i)=_*f (variableAt _ i);rw [co];exact fast i
  · intro i;rw [cr];exact slow i
  · exact bank_rank k l d c _ _ (Or.inr (mem_range_self a)) (Or.inr (mem_range_self b)) (dilation_rank lp _ _ cn mv)
end EAC.ResultI.Pivot15
end
