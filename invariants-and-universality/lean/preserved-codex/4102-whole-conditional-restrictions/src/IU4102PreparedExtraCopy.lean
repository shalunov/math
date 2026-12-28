import IU4102PreparedExtraWords

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101MarkerSpine
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101PhysicalRecordRestriction
open IU4101PhysicalPacketRoster IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
open IU4101UpperRenderedWord IU4101ActualSuccessorNOR IU4101PhysicalLabelWord
open IU4101SuccessorAlphabet IU4101MarkerOwnership IU4101ParentWordLift
open IU4101NumericBorel IU4101OrdinalWords IU4101SuccessorRecords IU4101PhysicalCandidate
open IU4101TwoSortStage IU4101LimitActualPath Classical
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i j w p q : M.obj} {m n l r u z a b y y' : N M}

open IU4101RestrictionSemanticCongruence IU4101CanonicalRawPoint

def pairedTriple (s : Setting M) (H d t : M.obj) (u z a : N M) :=
  cp (nameOf s.P s.B s.C s.E t u (keyAt s.P s.B s.C s.E d u a))
    (cp (lo (hi a)) (pairedWord s H d t u z (hi (hi a))))

def pairedRows (s : Setting M) (H d t : M.obj) (u z a : N M) :=
  tab (lo (triples a)) (fun j => pairedTriple s H d t u z (oldTriple a j))

theorem paired_rows_read (H d t : M.obj) (u z a : N M) (hl : l < lo (triples a)) :
    look (pairedRows s H d t u z a) l = pairedTriple s H d t u z (oldTriple a l) := by
  let j := Num.norm (V.root M)
  let f := (Num.const (triples a)).look j
  have ins : Inside (fun j => pairedTriple s H d t u z (oldTriple a j)) := graph_exists
    ((IU4101OrdinalWords.name_code s.P s.B s.C s.E (V.const t) (Num.const u)
      (symbol_at_code s.P s.B s.C s.E (V.const d) (Num.const u) f.lo)).cp
        (f.hi.lo.cp (paired_word_code s H d t u z f.hi.hi)))
  exact look_tab ins hl

theorem paired_key (one : ¬ Private (bookOf s h) d t k) (H : M.obj) (z a : N M) :
    keyAt s.P s.B s.C s.E d (rankIndex s.P k) a =
      keyAt s.P s.B s.C s.E t (rankIndex s.P k) (pairedTriple s H d t (rankIndex s.P k) z a) := by
  have mem : M.mem (keyAt s.P s.B s.C s.E d (rankIndex s.P k) a)
      (alphabet (bookOf s h) t k) := Classical.byContradiction fun bad =>
    one ⟨_,(alphabet_members _ _ _ _ _ _ _).mpr ⟨lo a,rfl⟩,bad⟩
  rw [pairedTriple,keyAt,keyAt,lo_cp]
  exact (first_name mem).1

theorem paired_rows_distinct (one : ¬ Private (bookOf s h) d t k)
    (dist : Distinct s.P s.B s.C s.E d (rankIndex s.P k) (triples a)) (H : M.obj) (z : N M) :
    Distinct s.P s.B s.C s.E t (rankIndex s.P k) (pairedRows s H d t (rankIndex s.P k) z a) := by
  intro l r hl hr ne eq
  rw [pairedRows,lo_tab] at hl hr
  rw [paired_rows_read s _ _ _ _ _ _ hl,paired_rows_read s _ _ _ _ _ _ hr,
    ← paired_key s h one,← paired_key s h one] at eq
  exact dist l r hl hr ne eq

theorem paired_render (one : ¬ Private (bookOf s h) d t k)
    (ok : Over s (extraAlphabet s h d t k i) d i (physicalWord s.P a))
    (left : sRank b = rankIndex s.P k ∧ rRank b = rankIndex s.P i)
    (eq : realize s.P s.B s.C s.E t b = recordAt s.P s.B s.C s.E t
      (rankIndex s.P k) (rankIndex s.P i)
      (cp (integer a) (cp (pairedWord s (shared (bookOf s h) d t k) d t
        (rankIndex s.P k) (rankIndex s.P i) (main a))
        (pairedRows s (shared (bookOf s h) d t k) d t (rankIndex s.P k) (rankIndex s.P i) a)))) :
    let H := shared (bookOf s h) d t k
    let u := rankIndex s.P k
    let z := rankIndex s.P i
    integer a = integer b ∧ WordMatch s H d t u z (main a) (main b) ∧
      lo (triples a) = lo (triples b) ∧ ∀ l, l < lo (triples a) →
        TripleMatch s H d t u z a b l l := by
  obtain ⟨sc,word,len,rows⟩ := realize_code_fields s left eq
  rw [pairedRows,lo_tab] at len
  refine ⟨sc.symm,extra_word s h (over_main s ok) word,len.symm,fun l hl => ?_⟩
  have r := rows l (len.symm ▸ hl)
  rw [paired_rows_read s _ _ _ _ _ _ hl] at r
  refine ⟨(paired_key s h one _ _ (oldTriple a l)).trans r.1.symm,?_,?_⟩
  · simpa only [pairedTriple,hi_cp,lo_cp] using r.2.1.symm
  apply extra_word s h (over_field s ok hl)
  simpa only [pairedTriple,hi_cp] using r.2.2

theorem extra_copy (act : Actual s h D₀) (e : Earlier s h d t k) (ia : M.mem i s.P.a)
    (pr : IU4102.succ k i) (one : ¬ Private (bookOf s h) d t k)
    (ok : Over s (extraAlphabet s h d t k i) d i (hi (term (bookOf s h) d i m))) :
    ∃ n, Restricted s (shared (bookOf s h) d t k) d t k i m n := by
  have nv : ¬ IU4102.void i := fun z => z _ (IU4103.succMem pr)
  have nl : ¬ IU4102.lim i := fun z => z.2 ⟨_,pr⟩
  simp only [term,bookOf,lowerView,ite_eq_right nv,ite_eq_right nl,hi_cp] at ok
  let H := shared (bookOf s h) d t k
  let u := rankIndex s.P k
  let z := rankIndex s.P i
  let a := full s d i m
  let data := cp (integer a) (cp (pairedWord s H d t u z (main a)) (pairedRows s H d t u z a))
  have leg : LogicalRecord s.P s.B s.C s.E t u z (recordAt s.P s.B s.C s.E t u z data) := by
    refine encoded_record.mpr ⟨data,?_,rfl⟩
    unfold data
    rw [hi_cp,hi_cp]
    exact paired_rows_distinct s h one (full_distinct s ia pr d m) H z
  obtain ⟨n,par,eq⟩ := put_across s h act e ia pr m leg
  let b := full s t i n
  obtain ⟨sc,word,len,rows⟩ := paired_render s h one (a:=a) ok (full_ranks s ia pr t n) eq
  have kept : keptAt s H d u a = keptAt s H t u b := by
    unfold keptAt
    rw [← len]
    apply positions_congr_inside (kept_by_code s H d u a) (kept_by_code s H t u b)
    intro l hl
    unfold KeptBy
    rw [(rows l hl).1]
  refine ⟨n,restricted_of_fields s ia pr ⟨sc,par.1,par.2,word,congrArg lo kept,?_⟩⟩
  intro l hl
  change TripleMatch s H d t u z a b _ (look (keptAt s H t u b) l)
  rw [← kept]
  exact rows _ (kept_old s H d u a hl).1

theorem hidden_extra (act : Actual s h D₀) (e : Earlier s h d t k) (ia : M.mem i s.P.a)
    (pr : IU4102.succ k i) (one : ¬ Private (bookOf s h) d t k)
    (loc : LocalOnly s h d t k i) :
    ∃ x, M.mem x (alphabet (bookOf s h) d i) ∧ ¬ M.mem x (extraAlphabet s h d t k i) := by
  obtain ⟨m,bad⟩ := loc
  apply Classical.byContradiction
  intro no
  apply bad
  apply extra_copy s h act e ia pr one
  intro l hl
  exact Classical.byContradiction fun out => no ⟨_,over_alphabet s h d i _ l hl,out⟩

#print axioms extra_copy
#print axioms hidden_extra
end IU4102PreparedSplit
