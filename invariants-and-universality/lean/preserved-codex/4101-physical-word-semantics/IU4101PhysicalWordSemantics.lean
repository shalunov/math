import IU4101RenderSemanticCongruence

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101TwoSortStage IU4101OrdinalAlphabet IU4101OrderedNumericWords IU4101UpperSemanticPlacement
open IU4101PhysicalLabelWord IU4101PhysicalRecordRestriction IU4101RenderedRestrictionWords
open IU4101MarkerSpine IU4101MarkerOwnership IU4101SuccessorRecords IU4102.Native Classical
noncomputable section
namespace IU4101PhysicalWordSemantics
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 85000000
set_option maxRecDepth 17000

theorem semantic_word_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj}
    {r a b : Γ → N M} (dD : V A D) (dr : Num A r) (da : Num A a) (db : Num A b) :
    IU823FO.D A (fun t => SemanticWord P B C E (D t) (r t) (a t) (b t)) := by
  apply IU823FO.D.and (da.lo.eq db.lo)
  apply IU823FO.D.allN
  let i := Num.norm (V.last A)
  exact (i.lt da.up.lo).imp ((symbol_at_code P B C E dD.up dr.up (da.up.look i)).eq
    (symbol_at_code P B C E dD.up dr.up (db.up.look i)))

theorem snoc_semantic {P : RawPlan M} {B C E D : M.obj} {r a b c d : N M}
    (w : SemanticWord P B C E D r a b)
    (v : symbolAt P B C E D r c = symbolAt P B C E D r d) :
    SemanticWord P B C E D r (snoc a c) (snoc b d) := by
  refine ⟨by rw [snoc_len,snoc_len,w.1],?_⟩
  intro j h
  rw [snoc_len] at h
  rcases ltS.mp h with same|smaller
  · rw [same,snoc_read_last,w.1,snoc_read_last]
    exact v
  · rw [snoc_read_old _ _ smaller,snoc_read_old _ _ (w.1 ▸ smaller)]
    exact w.2 j smaller

theorem append_semantic {P : RawPlan M} {B C E D : M.obj} {r a b c d : N M}
    (w : SemanticWord P B C E D r a b) (v : SemanticWord P B C E D r c d) :
    SemanticWord P B C E D r (append a c) (append b d) := by
  let Q (n : N M) := n ≤ lo c → SemanticWord P B C E D r (appendPrefix a c n) (appendPrefix b d n)
  have dc : IU823FO.D (base M) (fun t => Q (asN M t)) := by
    let n := Num.norm (V.root M)
    exact (n.le (Num.const (lo c))).imp
      (semantic_word_code P B C E (V.const D) (Num.const r)
        (append_prefix_code (Num.const a) (Num.const c) n)
        (append_prefix_code (Num.const b) (Num.const d) n))
  change SemanticWord P B C E D r (appendPrefix a c (lo c)) (appendPrefix b d (lo d))
  rw [← v.1]
  apply IU823FO.D.ind (r:=Q) dc _ _ (lo c) (refl _)
  · intro _
    rw [append_prefix_zero,append_prefix_zero]
    exact w
  · intro i ih le
    have less : i < lo c := tll (next i) le
    rw [append_prefix_succ,append_prefix_succ]
    exact snoc_semantic (ih (le_of_lt less)) (v.2 i less)

theorem word_of_record_semantic {P : RawPlan M} {B C E D : M.obj} {q p : N M}
    (s : sRank q = sRank p) (r : rRank q = rRank p)
    (sa : active P (sRank q)) (ra : active P (rRank q))
    (mark : MarkStep P (sRank q) (rRank q))
    (rec : SemanticRecord P B C E D q p) :
    SemanticWord P B C E D (rRank q) (physicalWord P q) (physicalWord P p) := by
  let Q (n : N M) := n ≤ lo (triples q) →
    SemanticWord P B C E D (rRank q) (wordPrefix P q n) (wordPrefix P p n)
  have dc : IU823FO.D (base M) (fun t => Q (asN M t)) := by
    let n := Num.norm (V.root M)
    exact (n.le (Num.const (lo (triples q)))).imp
      (semantic_word_code P B C E (V.const D) (Num.const (rRank q))
        (word_prefix_code P (Num.const q) n) (word_prefix_code P (Num.const p) n))
  unfold physicalWord
  rw [← rec.tripleLength]
  apply IU823FO.D.ind (r:=Q) dc _ _ (lo (triples q)) (refl _)
  · intro _
    rw [word_prefix_zero,word_prefix_zero]
    unfold initialWord
    by_cases h : lo (parentPart q) = 0
    · rw [ite_eq_left h,ite_eq_left (rec.parentPresence.mp h)]
      exact rec.mainWord
    · rw [ite_eq_right h,ite_eq_right (fun f => h (rec.parentPresence.mpr f))]
      exact append_semantic (rec.parentFields h).2 rec.mainWord
  · intro i ih le
    have less : i < lo (triples q) := tll (next i) le
    obtain ⟨key,_,body⟩ := rec.tripleFields i less
    have same : symbolAt P B C E D (rRank q) (entryMarker P q i) =
        symbolAt P B C E D (rRank q) (entryMarker P p i) := by
      unfold entryMarker oldTriple
      unfold keyAt at key
      rw [← s,← r]
      exact mark_preserves sa ra mark (by rwa [← s] at key)
    rw [word_prefix_succ,word_prefix_succ]
    exact append_semantic (snoc_semantic (ih (le_of_lt less)) same) body

end IU4101PhysicalWordSemantics
