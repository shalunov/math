import IU4101ChosenKeyRoster
import IU4101MixedLookup

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101TwoSortStage IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101RecordKeyFilter
open IU4101SuccessorRecords IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction
open IU4101PhysicalLookupJoin IU4101LowerWordReadback IU4101OrderedNumericWords Classical
noncomputable section
namespace IU4101LowerFamilyPlacement
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 80000000
set_option maxRecDepth 18000

/-- Input finite roster of actual visible label / finite actual word pairs. -/
def lab (w i : N M) := lo (look w i)
def word (w i : N M) := hi (look w i)

def names (w : N M) := iter (emptyNum M) (fun i acc => append acc (word w i))

theorem names_code {w n : Γ → N M} (dw : Num A w) (dn : Num A n) :
    Num A (fun x => names (w x) (n x)) :=
  Num.iter (s:=fun x i acc => append acc (word (w x) i)) (Num.const (emptyNum M)) dn
    (append_code (Num.norm (V.last A.up)) (dw.up.up.look (Num.norm (V.last A)).up).hi)

theorem covers_names (w n : N M) :
    ∀ i j : N M, i < n → j < lo (word w i) →
      ∃ k : N M, k < lo (names w n) ∧ look (names w n) k = look (word w i) j := by
  let F (n : N M) := ∀ i j : N M, i < n → j < lo (word w i) →
    ∃ k : N M, k < lo (names w n) ∧ look (names w n) k = look (word w i) j
  have code : IU823FO.D (base M) (fun x => F (asN M x)) := by
    apply IU823FO.D.allN
    apply IU823FO.D.allN
    let n := (Num.norm (V.root M)).up.up
    let i := (Num.norm (V.last (base M))).up
    let j := Num.norm (V.last (base M).up)
    let wi := ((Num.const w).look i).hi
    let a := names_code (Num.const w) n
    apply IU823FO.D.imp (i.lt n)
    apply IU823FO.D.imp (j.lt wi.lo)
    apply IU823FO.D.exN
    let k := Num.norm (V.last (base M).up.up)
    exact (k.lt a.up.lo).and ((a.up.look k).eq (wi.look j).up)
  have step : Step (fun i z => append z (word w i)) :=
    fun i z => append_code z ((Num.const w).look i).hi
  apply IU823FO.D.ind (r:=F) code _ _ n
  · intro i j h
    exact (lt0 i h).elim
  · intro n ih i j h hj
    have e : names w (S n) = append (names w n) (word w n) := iter_succ _ step n
    rw [e]
    rcases ltS.mp h with rfl|lt
    · exact ⟨plus (lo (names w i)) j,(append_length _ _).symm ▸ plus_strict_right _ hj,
        append_read_right _ _ hj⟩
    · obtain ⟨k,ka,kx⟩ := ih i j lt hj
      have h := append_left (names w n) (word w n)
      exact ⟨k,tll ka h.1,(h.2 k ka).trans kx⟩

def setTriples (q v : N M) :=
  cp (sRank q) (cp (rRank q) (cp (tests q)
    (cp (parentPart q) (cp (integer q) (cp (main q) v)))))

theorem set_triples_code {q v : Γ → N M} (dq : Num A q) (dv : Num A v) :
    Num A (fun x => setTriples (q x) (v x)) :=
  dq.lo.cp (dq.hi.lo.cp (dq.hi.hi.lo.cp (dq.hi.hi.hi.lo.cp
    (dq.hi.hi.hi.hi.lo.cp (dq.hi.hi.hi.hi.hi.lo.cp dv)))))

theorem set_triples_read (q v : N M) :
    sRank (setTriples q v) = sRank q ∧ rRank (setTriples q v) = rRank q ∧
      tests (setTriples q v) = tests q ∧ parentPart (setTriples q v) = parentPart q ∧
      integer (setTriples q v) = integer q ∧ main (setTriples q v) = main q ∧
      IU4101PhysicalRecordRestriction.triples (setTriples q v) = v := by
  simp only [setTriples,sRank,rRank,tests,parentPart,IU4101RenderedRestrictionWords.datum,recordPart,integer,main,
    IU4101PhysicalRecordRestriction.triples,lo_cp,hi_cp,and_self]

def placed (P : RawPlan M) (B C E D : M.obj) (q w : N M) :=
  setTriples q (IU4101ChosenKeyRoster.triples P B C E D (sRank q) (names w (lo w)))

def lowerView (P : RawPlan M) (T B C E D : M.obj) (q w i : N M) :=
  cp (lab w i) (hi (restriction P T B C E D (withTests q (word w i))))

/-- A single actual distinct-key augmentation works for every pair
    of old lower endpoints in an internally finite roster. The
    physical restriction bodies separate them even when their labels
    agree, provided their actual words then differ at a common
    position. Nothing about lookup values is assumed. -/
theorem actual_lower_family_separation {P : RawPlan M} {T B C E D : M.obj} {q : N M}
    (ar : active P (sRank q)) (w : N M)
    (distinct : ∀ i j : N M, i < lo w → j < lo w → i ≠ j → lab w i = lab w j →
      ∃ k : N M, k < lo (word w i) ∧ k < lo (word w j) ∧
        symbolAt P B C E D (sRank q) (look (word w i) k) ≠
          symbolAt P B C E D (sRank q) (look (word w j) k)) :
    let a := placed P B C E D q w
    Distinct P B C E D (sRank a) (IU4101PhysicalRecordRestriction.triples a) ∧
      ∀ i j : N M, i < lo w → j < lo w → i ≠ j →
        lowerView P T B C E D a w i ≠ lowerView P T B C E D a w j := by
  let names' := names w (lo w)
  let l := IU4101ChosenKeyRoster.triples P B C E D (sRank q) names'
  let a := setTriples q l
  have k := set_triples_read q l
  have sa : sRank a = sRank q := k.1
  have tl : IU4101PhysicalRecordRestriction.triples a = l := k.2.2.2.2.2.2
  obtain ⟨dk,ds,covered⟩ := IU4101ChosenKeyRoster.triples_spec P B C E D (sRank q) names'
  have da : Distinct P B C E D (sRank a) (IU4101PhysicalRecordRestriction.triples a) := by
    rwa [sa,tl]
  change Distinct P B C E D (sRank a) (IU4101PhysicalRecordRestriction.triples a) ∧ _
  refine ⟨da,fun i j hi hj ne eq => ?_⟩
  have same : lab w i = lab w j := by simpa only [lowerView,lo_cp] using congrArg lo eq
  obtain ⟨b,bi,bj,d⟩ := distinct i j hi hj ne same
  obtain ⟨k',hh,read⟩ := covers_names w (lo w) i b hi bi
  obtain ⟨e,el,ec⟩ := covered k' hh
  have ec' : keyAt P B C E D (sRank q) (look l e) =
      symbolAt P B C E D (sRank q) (look (word w i) b) := by
    change look names' k' = look (word w i) b at read
    rw [←read]
    exact ec
  have iu : FitsKey P B C E D (sRank a) (word w i) (IU4101PhysicalRecordRestriction.triples a) e b := by
    unfold FitsKey
    rw [sa,tl]
    exact ⟨bi,ec'⟩
  have ju : ¬ FitsKey P B C E D (sRank a) (word w j) (IU4101PhysicalRecordRestriction.triples a) e b := by
    unfold FitsKey
    rw [sa,tl]
    exact fun v => d (ec'.symm.trans v.2)
  have eok : e < lo (IU4101PhysicalRecordRestriction.triples a) := by rwa [tl]
  have ns : NumeralsSeparate (IU4101PhysicalRecordRestriction.triples a) := by rwa [tl]
  exact a_kept_key_separates (T:=T) (sa.symm ▸ ar) da ns eok iu ju
    (by simpa only [lowerView,hi_cp,placed,a,l,names'] using congrArg IU823FO.hi eq)

end IU4101LowerFamilyPlacement
