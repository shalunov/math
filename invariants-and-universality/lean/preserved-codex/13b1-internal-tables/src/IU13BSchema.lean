import IU13BStability

/-! The previous finite list of closed Separation sentences all follow
from the same ordinary schema. The output slot is unused in each predicate.
Substituting the carrier there is checked by definitional reduction. -/
noncomputable section
namespace IU13B.Factor
open IU13B.Arith IU13B.First.Ground IUActualGroundForcing ZFSet
open IU13B.Internal IU13B.Tables
variable {M : Z} {P : InternalForcing M}

open IUActualGroundForcing.Membership

def body : Formula → Formula
  | .all f => body f
  | .ex (.all (.iff _ (.conj _ f))) => f
  | f => f

variable (P : InternalForcing M) (B : ModelsGround M) (sep : Separates M)
include P B sep

theorem poset_clauses : ModelsPoset M := by
  intro i
  apply (realize_iff P (B.base P) _ (i.closed)).mpr
  cases i
  · intro x1 h1 x2 h2 x3 h3 x4 h4
    exact cut P B sep _ (cons (cons (cons (cons (cons (by simp [Params]) h1) h2) h3) h4) P.carrier_mem)
      (body First.Ground.Syntax.PosetClause.carrier.code) (by simp only [List.length_cons,List.length_nil]; decide) h4
  · intro x1 h1 x2 h2
    exact cut P B sep _ (cons (cons (cons (by simp [Params]) h1) h2) P.carrier_mem)
      (body First.Ground.Syntax.PosetClause.order.code) (by simp only [List.length_cons,List.length_nil]; decide) h2

theorem read_clauses : ModelsRead M := by
  intro i
  apply (realize_iff P (B.base P) _ (i.closed)).mpr
  cases i
  · intro x1 h1 x2 h2 x3 h3 x4 h4
    exact cut P B sep _ (cons (cons (cons (cons (cons (by simp [Params]) h1) h2) h3) h4) P.carrier_mem)
      (body First.Ground.Syntax.ReadClause.insert.code) (by simp only [List.length_cons,List.length_nil]; decide) h4
  · intro x1 h1 x2 h2
    exact cut P B sep _ (cons (cons (cons (by simp [Params]) h1) h2) P.carrier_mem)
      (body First.Ground.Syntax.ReadClause.domain.code) (by simp only [List.length_cons,List.length_nil]; decide) h1

theorem decision_clauses : ModelsSeparation M := by
  intro i
  apply (realize_iff P (B.base P) _ (i.closed)).mpr
  cases i
  · intro x1 h1 x2 h2 x3 h3 x4 h4 x5 h5 x6 h6
    exact cut P B sep _ (cons (cons (cons (cons (cons (cons (cons (by simp [Params]) h1) h2) h3) h4) h5) h6) P.carrier_mem)
      (body First.Ground.Syntax.Clause.step.code) (by simp only [List.length_cons,List.length_nil]; decide) h6
  · intro x1 h1 x2 h2 x3 h3 x4 h4 x5 h5
    exact cut P B sep _ (cons (cons (cons (cons (cons (cons (by simp [Params]) h1) h2) h3) h4) h5) P.carrier_mem)
      (body First.Ground.Syntax.Clause.dense.code) (by simp only [List.length_cons,List.length_nil]; decide) h1
  · intro x1 h1 x2 h2 x3 h3 x4 h4 x5 h5 x6 h6
    exact cut P B sep _ (cons (cons (cons (cons (cons (cons (cons (by simp [Params]) h1) h2) h3) h4) h5) h6) P.carrier_mem)
      (body First.Ground.Syntax.Clause.bits.code) (by simp only [List.length_cons,List.length_nil]; decide) h5

theorem cut_clauses : ModelsCuts M := by
  intro i
  apply (realize_iff P (B.base P) _ (Internal.Syntax.closed i)).mpr
  cases i
  · intro x1 h1 x2 h2
    exact cut P B sep _ (cons (cons (cons (by simp [Params]) h1) h2) P.carrier_mem)
      (body Internal.Syntax.Req.long.form) (by simp only [List.length_cons,List.length_nil]; decide) h1
  · intro x1 h1 x2 h2
    exact cut P B sep _ (cons (cons (cons (by simp [Params]) h1) h2) P.carrier_mem)
      (body Internal.Syntax.Req.commit.form) (by simp only [List.length_cons,List.length_nil]; decide) h1
  · intro x1 h1 x2 h2 x3 h3
    exact cut P B sep _ (cons (cons (cons (cons (by simp [Params]) h1) h2) h3) P.carrier_mem)
      (body Internal.Syntax.Req.decide.form) (by simp only [List.length_cons,List.length_nil]; decide) h1
  · intro x1 h1 x2 h2
    exact cut P B sep _ (cons (cons (cons (by simp [Params]) h1) h2) P.carrier_mem)
      (body Internal.Syntax.Req.first.form) (by simp only [List.length_cons,List.length_nil]; decide) h1

theorem finite_clause : Tables.Syntax.finiteSep.Realize M [] := by
  apply (realize_iff P (B.base P) _ Tables.Syntax.finiteSep_closed).mpr
  intro x1 h1 x2 h2
  exact cut P B sep _ (cons (cons (cons (by simp [Params]) h1) h2) P.carrier_mem)
    (body Tables.Syntax.finiteSep) (by simp only [List.length_cons,List.length_nil]; decide) h1

theorem collect_clause : Tables.Syntax.collect.Realize M [] := by
  apply (realize_iff P (B.base P) _ Tables.Syntax.collect_closed).mpr
  intro x1 h1 x2 h2 x3 h3 x4 h4
  exact cut P B sep _ (cons (cons (cons (cons (cons (by simp [Params]) h1) h2) h3) h4) P.carrier_mem)
    (body Tables.Syntax.collect) (by simp only [List.length_cons,List.length_nil]; decide) h1

theorem compare_clause : Tables.Syntax.compare.Realize M [] := by
  apply (realize_iff P (B.base P) _ Tables.Syntax.compare_closed).mpr
  intro x1 h1 x2 h2 x3 h3 x4 h4
  exact cut P B sep _ (cons (cons (cons (cons (cons (by simp [Params]) h1) h2) h3) h4) P.carrier_mem)
    (body Tables.Syntax.compare) (by simp only [List.length_cons,List.length_nil]; decide) h1

theorem relation_clause : Internal.relationSep.Realize M [] := by
  apply (realize_iff P (B.base P) _ Internal.relationSep_closed).mpr
  intro x1 h1 x2 h2 x3 h3
  exact cut P B sep _ (cons (cons (cons (cons (by simp [Params]) h1) h2) h3) P.carrier_mem)
    (body Internal.relationSep) (by simp only [List.length_cons,List.length_nil]; decide) h1

end IU13B.Factor
