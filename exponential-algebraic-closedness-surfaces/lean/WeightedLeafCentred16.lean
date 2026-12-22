module
public import WeightedLeafReadouts16
public import WeightedLeafOldFibres16
public import StrictIntegerSliceRows15
@[expose] public section
noncomputable section
open Set Matrix Algebra MvPolynomial Cardinal
namespace EAC.ResultI.Weighted15.Leaf16
open Count.HP.Path.Relative StrictCone
variable {n k:ℕ} {K:Type}[Field K][Algebra ℂ K] {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}
abbrev tupleField {L:Type}[Field L][Algebra ℂ L] (A:Rows k n)(φ:OldRing q A→ₐ[ℂ]L):=
  IntermediateField.adjoin ℂ (range (φ∘oldBase q A))
theorem contains_reads {L:Type}[Field L][Algebra ℂ L](A:Rows k n)(φ:OldRing q A→ₐ[ℂ]L):
    ∀i,φ (addRead q A i)∈tupleField A φ ∧ φ (mulRead q A i)∈tupleField A φ:=by
  let T:=tupleField A φ
  have slot(j:Fin n⊕Fin k):φ (oldSlot q A (.inl j))∈T:=by
    apply IntermediateField.subset_adjoin
    refine ⟨finSumFinEquiv j,?_⟩;change φ (oldSlot q A (.inl (finSumFinEquiv.symm (finSumFinEquiv j))))=_;rw [Equiv.symm_apply_apply]
  intro i;refine ⟨?_,slot (.inr i)⟩
  rw [add_from_base,map_sum]
  apply T.sum_mem
  intro j _;rw [map_mul,map_intCast];exact T.mul_mem (T.intCast_mem _) (slot (.inl j))
def Centred (p:Point n)(A:Rows k n)(φ:OldRing q A→ₐ[ℂ]Mero.M):Prop:=
  ∀i c,φ (oldSlot q A i)=algebraMap ℂ Mero.M c→c=signals p (labels A i)
theorem fixed_pair_on_arc (hc:ClosedG V)(hq:Generic V q)(p:Point n)(A:Rows k n)
   (φ:OldRing q A→ₐ[ℂ]Mero.M)(cent:Centred p A φ)(nz:∀i,φ (mulRead q A i)≠0)
   (log:∀i,Mero.D (φ (mulRead q A i))=φ (mulRead q A i)*Mero.D (φ (addRead q A i)))
   {m:ℕ}(B:Rows m k)(rows:∀i, ∑j,(B i j:Mero.M)*Mero.D (φ (addRead q A j))=0):
   ∀i,φ (oldPair q A B i)=algebraMap ℂ Mero.M (coords (pairMap (B*A) p) i):=by
  intro i
  have dv:Mero.D (φ (oldPair q A B i))=0:=by
    cases i with
    | inl j=>
      rw [add_pair,map_sum];simp only [map_mul,map_intCast,←zsmul_eq_mul,map_sum,map_zsmul]
      simpa only [zsmul_eq_mul] using rows j
    | inr j=>
      rw [old_scale hq hc A B j φ nz]
      let y i:=φ (mulRead q A i)
      have d:=field_dlog_mon Mero.D y nz (B j)
      have divs(i):Mero.D (y i)/y i=Mero.D (φ (addRead q A i)):=by rw [log];exact mul_div_cancel_left₀ _ (nz i)
      simp only [divs,zsmul_eq_mul,rows] at d
      exact (div_eq_zero_iff.mp d).resolve_right (toricMon_nz _ nz)
  obtain ⟨c,eq⟩:=(Mero.constants_exact _).mp dv
  exact eq.trans (congrArg (algebraMap ℂ Mero.M) ((cent _ _ eq).trans (old_pair_exact A B p i)))

theorem independent_rank_uses_field {L:Type}[Field L][Algebra ℂ L]{m r:ℕ}(T:IntermediateField ℂ L)
   (x y:Fin m→L)(xm:∀i,x i∈T)(ym:∀i,y i∈T)(b:Fin r→Fin m)
   {h:ℕ}(j:Fin h→Coord r)(ind:AlgebraicIndependent ℂ (fun i=>Sum.elim (x∘b) (y∘b) (j i))):
   (h:Cardinal)≤trdeg ℂ T:=by
  have mem(i):Sum.elim (x∘b) (y∘b) (j i)∈T:=by
    rcases j i with t|t
    · exact xm _
    · exact ym _
  let v(i):T:=⟨_,mem i⟩
  have hi:AlgebraicIndependent ℂ v:=AlgebraicIndependent.of_comp T.val ind
  simpa only [mk_fin] using hi.cardinalMk_le_trdeg
end EAC.ResultI.Weighted15.Leaf16
end
