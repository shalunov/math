import MatchObstruction

/-! Partial reduction of §8.7.2. The alternatives below are not eliminated.
No declaration of the printed theorem is made here. -/
namespace IU872.ZF
universe u
variable {V : Type u}

namespace Ops.Model.ArrayData
variable {M : Ops V} {h : M.Model} {D q I a J b : V}
variable (A : h.ArrayData D q I a) (B : h.ArrayData D q J b)

/-- A realizing graph whose unique recorded table fails one of the
rowwise conclusions, using the exact Pattern and Factors definitions. -/
def SliceFailure (S U L T : V) :=
  ∃ f K, M.IsFun f (h.prod S (h.space I D)) (h.space J D) ∧
    M.Push (h.prod S (h.space I D)) (h.space J D) T f B.law ∧
    M.Sub K (h.prod I J) ∧ A.Recorded J S U L f K ∧
    ((¬ ∀ j, M.E j J → ∃ C, M.Column I K j C ∧ M.Finite C ∧ A.Factors S L K f j C) ∨
      ¬ M.Mass S U (fun s => ∀ j : M.El J, A.Pattern L K f s.val j.val))

theorem slice_failure_excludes {S U L T : V} (u : M.Ultra S U)
    (bad : A.SliceFailure B S U L T) : ¬ A.AllSupports B S U L T := by
  obtain ⟨f,K,ff,pf,sk,recK,cause⟩ := bad
  intro all
  obtain ⟨H,sh,_,col,pat,recH,_⟩ := all f ff pf
  obtain rfl := A.recorded_unique u sk sh recK recH
  exact cause.elim (fun no => no col) (fun no => no pat)

end Ops.Model.ArrayData

namespace ZFAD


set_option maxHeartbeats 3000000

/-- The left alternative is the requested conclusion for the given
objects. The others describe remaining mathematical obstructions. -/
theorem matching_reduction
    {V : Type u} {E : V → V → Prop} (z : ZFAD E)
    {S U I a J b : V} (uV : z.ops.Ultra S U)
    (hi : z.ops.Sub I z.ops.N) (hj : z.ops.Sub J z.ops.N)
    (ha : z.ops.IsFun a I z.model.tape)
    (hb : z.ops.IsFun b J z.model.tape) :
    z.model.Transfer S U I a J b ∧
    ∀ D q L, z.model.Degrees D q L →
      ∀ (A : z.model.ArrayData D q I a)
        (B : z.model.ArrayData D q J b) (T : V),
        z.model.Tensor S (z.model.space I D) U A.law T →
        (z.ops.Ultra (z.model.space I D) A.law ∧
        z.ops.Ultra (z.model.space J D) B.law ∧
        A.ObjectStatement B S U L T) ∨
        A.ApproxFailure ∨ B.ApproxFailure ∨ B.ExceptionalLower L ∨ A.SliceFailure B S U L T := by
  obtain ⟨transfer,join⟩ := z.statement_transfer uV hi hj ha hb
  refine ⟨transfer,?_⟩
  intro D q L d A B T t
  rcases A.decide_or_failure d with da|bad
  case inr => exact .inr (.inl bad)
  rcases B.decide_or_failure d with db|bad
  case inr => exact .inr (.inr (.inl bad))
  have ua := A.ultra_iff.mpr ⟨A.meet,da⟩
  have ub := B.ultra_iff.mpr ⟨B.meet,db⟩
  by_cases ex : B.ExceptionalLower L
  · exact .inr (.inr (.inr (.inl ex)))
  by_cases bad : A.SliceFailure B S U L T
  · exact .inr (.inr (.inr (.inr bad)))
  refine .inl ⟨ua,ub,(join D q L d A B T t).2.mpr ⟨?_,z.match_reverse d A B uV t db⟩⟩
  intro f ff pf
  obtain ⟨K,sk,recK⟩ := A.incidence z.rounds uV ua hj L f
  obtain ⟨dis,bd⟩ := (z.match_obstruction d A B uV t ff pf sk recK).resolve_right ex
  have columns : ∀ j, E j J → ∃ C, z.ops.Column I K j C ∧ z.ops.Finite C ∧
      A.Factors S L K f j C :=
    Classical.byContradiction fun no => bad ⟨f,K,ff,pf,sk,recK,.inl no⟩
  have pat : z.ops.Mass S U (fun s => ∀ j : z.ops.El J, A.Pattern L K f s.val j.val) :=
    Classical.byContradiction fun no => bad ⟨f,K,ff,pf,sk,recK,.inr no⟩
  obtain ⟨H,eh⟩ := z.model.sep J (fun j => ¬ ∃ i, z.ops.App K i j) (by zf_form)
  obtain ⟨c,W,res,fc,sample,rk⟩ := z.match_empty_image A B d uV t ff pf eh pat
  exact ⟨K,sk,dis,columns,pat,recK,bd,H,c,W,eh,res,fc,sample,rk⟩

end ZFAD
end IU872.ZF
