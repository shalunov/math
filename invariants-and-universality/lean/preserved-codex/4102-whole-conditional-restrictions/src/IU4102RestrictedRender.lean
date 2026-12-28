import IU4102RestrictedFields

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101PhysicalRecordRestriction
open IU4101PhysicalPacketRoster IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i c c' p p' q q' : M.obj} {m n l r U V' : N M}

open IU4101NumericBorel IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101RenderVectors Classical
open IU4101UpperRenderedWord IU4101ActualSuccessorNOR IU4101PhysicalLabelWord
open IU4101SuccessorAlphabet IU4101MarkerSpine IU4101DepthSort
variable {a b u z j : N M}

theorem seen_test (d : M.obj) (u U a : N M) :
    TestCode (Seen s.P s.B s.C s.E d u U (triples a)) :=
  fun j => seen_code s.P s.B s.C s.E (V.const d) (Num.const u)
    (Num.const U) (Num.const (triples a)) j

theorem refilter_match (test : Cross s.P s.B s.C s.E d t u U V')
    (eq : RestrictionMatch s H d t u z a b) :
    refilter (Seen s.P s.B s.C s.E d u U (triples a)) (keptAt s H d u a) =
    refilter (Seen s.P s.B s.C s.E t u V' (triples b)) (keptAt s H t u b) := by
  unfold refilter
  rw [← eq.count]
  apply positions_congr_inside
    (p:=fun j => Seen s.P s.B s.C s.E d u U (triples a) (look (keptAt s H d u a) j))
    (q:=fun j => Seen s.P s.B s.C s.E t u V' (triples b) (look (keptAt s H t u b) j))
    (fun j => seen_test s d u U a ((Num.const (keptAt s H d u a)).look j))
    (fun j => seen_test s t u V' b ((Num.const (keptAt s H t u b)).look j))
  intro j hj
  have key := (eq.rows j hj).1
  constructor
  · rintro ⟨l,ll,hit⟩
    exact ⟨l,test.1 ▸ ll,key.symm.trans (hit.trans (test.2 l ll))⟩
  rintro ⟨l,ll,hit⟩
  have lt := test.1.symm ▸ ll
  exact ⟨l,lt,key.trans (hit.trans (test.2 l lt).symm)⟩

theorem seen_sub (a : N M) (on : Within s H d u U) :
    ∀ j, Seen s.P s.B s.C s.E d u U (triples a) j → KeptBy s H d u a j := by
  rintro j ⟨l,ll,hit⟩
  change M.mem (keyAt s.P s.B s.C s.E d u (look (triples a) j)) H
  exact hit.symm ▸ on l ll

theorem match_render_rows (au : active s.P u) (az : active s.P z)
    (pr : IU4102.succ (rank s.P.I u) (rank s.P.I z))
    (left : sRank a = u ∧ rRank a = z) (right : sRank b = u ∧ rRank b = z)
    (on : Within s H d u U) (test : Cross s.P s.B s.C s.E d t u U V')
    (eq : RestrictionMatch s H d t u z a b) : rowsOf s d a U = rowsOf s t b V' := by
  have on' : Within s H t u V' := fun l hl =>
    (test.2 _ (test.1.symm ▸ hl)) ▸ on _ (test.1.symm ▸ hl)
  have fa := positions_sub (kept_by_code s H d u a) (seen_test s d u U a)
    (seen_sub s a on) (lo (triples a))
  have fb := positions_sub (kept_by_code s H t u b) (seen_test s t u V' b)
    (seen_sub s b on') (lo (triples b))
  have key := refilter_match s test eq
  have rowsA := rows_read s au left.1 left.2 d U
  have rowsB := rows_read s au right.1 right.2 t V'
  have len := fa.1.trans ((congrArg lo key).trans fb.1.symm)
  have sizes := rowsA.1.trans (len.trans rowsB.1.symm)
  apply collect_ext (render_triple_code s.P s.T s.B s.C s.E) sizes
  change ∀ j, j < lo (rowsOf s d a U) → look (rowsOf s d a U) j = look (rowsOf s t b V') j
  rw [rowsA.1]
  intro j hj
  rw [rowsA.2 j hj,rowsB.2 j (len ▸ hj)]
  have qa := fa.2 j hj
  have qb := fb.2 j (len ▸ hj)
  unfold keptAt at key
  rw [← key] at qb
  unfold filterIndex
  rw [qa,qb]
  obtain ⟨keq,num,wd⟩ := eq.rows _ (refilter_read (seen_test s d u U a)
    (keptAt s H d u a) (fa.1 ▸ hj))
  unfold displayedRow
  exact congr (congrArg cp (key_cross (s:=s) test keq))
    (congr (congrArg cp num) (word_render_match s au az pr on test wd))

theorem match_render (au : active s.P u) (az : active s.P z)
    (pr : IU4102.succ (rank s.P.I u) (rank s.P.I z))
    (left : sRank a = u ∧ rRank a = z) (right : sRank b = u ∧ rRank b = z)
    (on : Within s H d u U) (test : Cross s.P s.B s.C s.E d t u U V')
    (eq : RestrictionMatch s H d t u z a b) :
    restriction s.P s.T s.B s.C s.E d (withTests a U) =
      restriction s.P s.T s.B s.C s.E t (withTests b V') := by
  have parent : parentAt s d u z a U = parentAt s t u z b V' := by
    unfold parentAt
    by_cases h₀ : lo (parentPart a) = 0
    · rw [ite_eq_left h₀,ite_eq_left (eq.absent.mp h₀)]
    rw [ite_eq_right h₀,ite_eq_right (mt eq.absent.mpr h₀),(eq.parent h₀).1,
      word_render_match s au az pr on test (eq.parent h₀).2]
  rw [fields_trial s left.1 left.2,fields_trial s right.1 right.2,eq.scalar,parent,
    word_render_match s au az pr on test eq.mainWord,
    match_render_rows s au az pr left right on test eq]

theorem restricted_of_fields (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (eq : RestrictionMatch s H d t (rankIndex s.P k) (rankIndex s.P i)
      (full s d i m) (full s t i n)) :
    Restricted s H d t k i m n := by
  have ka := s.trees.height.1 _ ia _ (IU4103.succMem pr)
  obtain ⟨kEq,au⟩ := rank_index_actual (P:=s.P) ka
  obtain ⟨iEq,az⟩ := rank_index_actual (P:=s.P) ia
  intro U V' on test
  exact match_render s au az (by rwa [kEq,iEq]) (full_ranks s ia pr _ _)
    (full_ranks s ia pr _ _) on test eq

#print axioms match_render_rows
#print axioms match_render
#print axioms restricted_of_fields
end IU4102PreparedSplit
