module
public import WeightedTrueReplacement16
public import WeightedPrescribedDegree15
public import WeightedCutMultiple15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ContDiff
namespace EAC.ResultI.Weighted15.Fan
open Normal14
variable {n d:ℕ}
theorem realbase_avoids {D:BP d} (nz:D≠0):∃u:Fin d→ℝ,eval (realBase u) D≠0:=by
  by_contra! no;apply nz
  apply MvPolynomial.funext_set (fun _=>range Complex.ofReal) (fun _=>Set.infinite_range_of_injective Complex.ofReal_injective)
  intro x hx;choose v hv using fun i=>hx i trivial
  have eq:realBase v=x:=funext hv
  rw [←eq,map_zero,no]

theorem real_sheet_avoids {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id (d+1))
    (P:Fin d→BP n) (dom:Dominant S (fun x i=>eval x (P i)))
    (f:BP n) (non:∃x∈S,eval x f≠0):
    ∃x∈S,eval x f≠0 ∧ ∃v:Fin d→ℝ,(fun i=>eval x (P i))=realBase v:=by
  obtain ⟨R⟩:=prescribed_root_chart S pr up P dom
  obtain ⟨G,H,gn,eq⟩:=cut_multiple S pr up P f non
  obtain ⟨v,ok⟩:=realbase_avoids (mul_ne_zero R.nz gn)
  rw [map_mul] at ok
  have deg:=(R.fiber_degree (realBase v) (left_ne_zero_of_mul ok)).2
  have pos:=R.pos
  rw [←deg] at pos
  have ne:(S∩(fun z:Vec n=>fun i=>eval z (P i)) ⁻¹' {realBase v}).Nonempty:=by
    by_contra empty;rw [Set.not_nonempty_iff_eq_empty.mp empty,Set.ncard_empty] at pos;omega
  obtain ⟨x,xs,id⟩:=ne
  have ee:(fun i=>eval x (P i))=realBase v:=id
  have eg:=eq x xs
  rw [ee] at eg
  exact ⟨x,xs,left_ne_zero_of_mul (eg ▸ right_ne_zero_of_mul ok),v,ee⟩

theorem binary_face (L:Vec n→L[ℂ]ℂ) (x:Vec n) (z:(L x).im=0):
    leadingFace (binary L) 0 1 x:=by
  constructor
  · simpa [binary] using z
  · intro i;fin_cases i <;>simp [binary,z]
theorem binary_pair_active {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (Q:Fin 2→BP n) (dq:Dominant S (fun x i=>eval x (Q i)))
    (L M:Vec n→L[ℂ]ℂ) (ind:Dominant S (fun x=>![L x,M x])):
    ActiveProjection S Q (binary L) (binary M):=by
  by_contra no
  obtain ⟨f,nf,cut⟩:=fixed_separator pr up Q dq (binary L) (binary M) no
  let P:Fin 2→BP n:=![linearPoly L,linearPoly M]
  have ev (x:Vec n):(fun i=>eval x (P i))=![L x,M x]:=by
    funext i;fin_cases i <;>simp [P]
  obtain ⟨x,xs,fx,v,id⟩:=real_sheet_avoids pr up P (by rwa [funext ev]) f nf
  rw [ev] at id
  have zl:(L x).im=0:=congrArg Complex.im (congrFun id 0)
  have zm:(M x).im=0:=congrArg Complex.im (congrFun id 1)
  apply fx;apply cut
  exact ⟨xs,0,1,0,1,by simpa [binary] using ind,binary_face L x zl,binary_face M x zm⟩
end EAC.ResultI.Weighted15.Fan
end
