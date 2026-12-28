import IU4102HiddenKeyTable
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101PhysicalRecordRestriction
open IU4101PhysicalPacketRoster IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
open IU4101NumericBorel IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101RenderVectors Classical
open IU4101UpperRenderedWord IU4101ActualSuccessorNOR IU4101PhysicalLabelWord
open IU4101SuccessorAlphabet IU4101MarkerSpine IU4101DepthSort
open IU4101PhysicalCandidate IU4101OrdinalWords IU4101LimitActualPath IU4101TwoSortStage
open IU4101LookupBank IU4101RankLabelledDemands IU4101FirstSuccessorRestriction IU4101FiniteRenderBorel
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 48000000
set_option maxRecDepth 17000

open IU4101LowerFamilyPlacement
namespace Hidden

def tagNumber (q c j : N M) :=
  if j < c then constField (lo (hi (oldTriple q j))) else variableField j

def newTriple (q c n j : N M) :=
  cp (lo (oldTriple q j)) (cp (field n (tagNumber q c j)) (hi (hi (oldTriple q j))))

def refill (q c n : N M) := setTriples q (tab (lo (triples q)) (newTriple q c n))

theorem tag_code {q c j : Γ → N M} (dq : Num A q) (dc : Num A c) (dj : Num A j) :
    Num A (fun t => tagNumber (q t) (c t) (j t)) :=
  Num.cond (dj.lt dc) ((Num.const 0).cp (old_triple_code dq dj).hi.lo) ((Num.const 1).cp dj)

theorem new_code {q c n j : Γ → N M} (dq : Num A q) (dc : Num A c) (dn : Num A n) (dj : Num A j) :
    Num A (fun t => newTriple (q t) (c t) (n t) (j t)) :=
  let r := old_triple_code dq dj
  r.lo.cp ((field_code dn (tag_code dq dc dj)).cp r.hi.hi)

theorem refill_code {q c n : Γ → N M} (dq : Num A q) (dc : Num A c) (dn : Num A n) :
    Num A (fun t => refill (q t) (c t) (n t)) :=
  set_triples_code dq (dq.hi.hi.hi.hi.hi.hi.lo.tab
    (new_code dq.up dc.up dn.up (Num.norm (V.last A))))

theorem refilled (q c n : N M) :
    sRank (refill q c n) = sRank q ∧ rRank (refill q c n) = rRank q ∧
      parentPart (refill q c n) = parentPart q ∧ integer (refill q c n) = integer q ∧
      main (refill q c n) = main q ∧ lo (triples (refill q c n)) = lo (triples q) := by
  obtain ⟨e,f,_,p,i,m,t⟩ := set_triples_read q (tab (lo (triples q)) (newTriple q c n))
  exact ⟨e,f,p,i,m,(congrArg lo t).trans (lo_tab _ _)⟩

theorem refilled_row (q c n : N M) {j : N M} (hj : j < lo (triples q)) :
    lo (oldTriple (refill q c n) j) = lo (oldTriple q j) ∧
    lo (hi (oldTriple (refill q c n) j)) = field n (tagNumber q c j) ∧
    hi (hi (oldTriple (refill q c n) j)) = hi (hi (oldTriple q j)) := by
  have e : oldTriple (refill q c n) j = newTriple q c n j := by
    rw [oldTriple,refill,(set_triples_read _ _).2.2.2.2.2.2]
    exact look_tab (graph_exists
      (new_code (Num.const q) (Num.const c) (Num.const n) (Num.norm (V.root M)))) hj
  simp only [e,newTriple,lo_cp,hi_cp,and_self]

theorem refilled_word (P : RawPlan M) (q c n : N M) :
    physicalWord P (refill q c n) = physicalWord P q := by
  let a := refill q c n
  obtain ⟨sr,rr,pr,_,mn,len⟩ := refilled q c n
  unfold physicalWord
  rw [len]
  let R (j : N M) := j ≤ lo (triples q) → wordPrefix P a j = wordPrefix P q j
  have code : D (base M) (fun t => R (asN M t)) := by
    let i := Num.norm (V.root M)
    let b := Num.const (A:=base M) (lo (triples q))
    exact ((i.eq b).or (i.lt b)).imp ((word_prefix_code P (Num.const a) i).eq
      (word_prefix_code P (Num.const q) i))
  apply D.ind (r:=R) code _ _ _ (IU823FO.refl _)
  · intro _
    unfold a
    simp only [word_prefix_zero,initialWord,pr,mn,liftedParent,parentWord,parentRank,rr]
  intro j ih le
  have hj := Sle.mp le
  obtain ⟨x,_,y⟩ := refilled_row q c n hj
  rw [word_prefix_succ,word_prefix_succ,ih (.inr hj)]
  unfold a entryMarker
  rw [x,y,sr,rr]

def lengths (q c : N M) :=
  tab (lo (triples q)) (fun j => cp (tagNumber q c j) (lo (hi (hi (oldTriple q j)))))

theorem lengths_code {q c : Γ → N M} (dq : Num A q) (dc : Num A c) :
    Num A (fun t => lengths (q t) (c t)) :=
  let j := Num.norm (V.last A)
  dq.hi.hi.hi.hi.hi.hi.lo.tab ((tag_code dq.up dc.up j).cp (old_triple_code dq.up j).hi.hi.lo)

theorem refilled_label (q c n : N M) :
    physicalLabel (refill q c n) =
      cp (integer q) (cp (optionalParentLabel q) (cp (lo (main q)) (evalUp n (lengths q c)))) := by
  obtain ⟨_,_,pr,i,m,len⟩ := refilled q c n
  have tail : tripleTail (refill q c n) = evalUp n (lengths q c) := by
    unfold tripleTail evalUp
    rw [len,show lo (lengths q c) = lo (triples q) from lo_tab _ _]
    apply tab_congr_inside
      (fun dj => triple_number_length_code (Num.const _) dj)
      (fun dj => (field_code (Num.const _) ((Num.const _).look dj).lo).cp ((Num.const _).look dj).hi)
    intro j hj
    let z := Num.norm (V.root M)
    have e : look (lengths q c) j = cp (tagNumber q c j) (lo (hi (hi (oldTriple q j)))) :=
      look_tab (graph_exists ((tag_code (Num.const q) (Num.const c) z).cp
        (old_triple_code (Num.const q) z).hi.hi.lo)) hj
    rw [tripleNumberLength,e,lo_cp,hi_cp,(refilled_row q c n hj).2.1,(refilled_row q c n hj).2.2]
  simp only [physicalLabel,optionalParentLabel,parentWord,parentLabel,pr,i,m,tail]

end Hidden

#print axioms Hidden.refilled_row
#print axioms Hidden.refilled_word
#print axioms Hidden.refilled_label
end IU4102PreparedSplit
