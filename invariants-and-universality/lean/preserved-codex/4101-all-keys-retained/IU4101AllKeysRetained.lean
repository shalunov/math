import IU4101PhysicalRecordRestriction

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101TwoSortStage IU4101FirstSuccessorAlphabet IU4101FirstSuccessorRecords IU4101NumericBorel
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101PhysicalKeyBorel IU4101RenderedRestrictionWords
open IU4101RecordKeyFilter IU4101SuccessorRecords IU4101PhysicalRecordRestriction Classical
noncomputable section
namespace IU4101AllKeysRetained
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 75000000
set_option maxRecDepth 17000

/-- Keeping every position really is the identity on the entire
internally finite sequence, not just injective on externally
mentioned positions. -/
theorem every_position {p : N M → Prop} (dp : TestCode p) (n : N M)
    (all : ∀ i : N M, i < n → p i) :
    lo (positions p n) = n ∧ ∀ i : N M, i < n → look (positions p n) i = i := by
  let F (n : N M) := (∀ i : N M, i < n → p i) →
    lo (positions p n) = n ∧ ∀ i : N M, i < n → look (positions p n) i = i
  have code : IU823FO.D (base M) (fun x => F (asN M x)) := by
    let n := Num.norm (V.root M)
    let i := Num.norm (V.last (base M))
    let v := positions_code dp n
    apply IU823FO.D.imp
    · exact IU823FO.D.allN (r:=fun x i => i < asN M x → p i) ((i.lt n.up).imp (dp i))
    · exact (v.lo.eq n).and (IU823FO.D.allN (r:=fun x i => i < asN M x →
        look (positions p (asN M x)) i = i) ((i.lt n.up).imp ((v.up.look i).eq i)))
  apply IU823FO.D.ind (r:=F) code _ _ n all
  · intro _
    rw [pos_zero dp]
    exact ⟨lo_tab _ _,fun i h => (lt0 i h).elim⟩
  · intro n ih h
    obtain ⟨l,rd⟩ := ih (fun i lt => h i (IU823FO.trans lt (next n)))
    have hn := h n (next n)
    rw [pos_succ dp,ite_eq_left hn]
    refine ⟨by rw [snoc_len,l],fun i hi => ?_⟩
    rcases ltS.mp hi with e|lt
    · subst i
      have z := snoc_read_last (positions p n) n
      rwa [l] at z
    · rw [snoc_read_old _ _ (l.symm ▸ lt),rd i lt]

def AllKeys (P : RawPlan M) (B C E D : M.obj) (q : N M) :=
  ∀ i : N M, i < lo (triples q) → Seen P B C E D (sRank q) (tests q) (triples q) i

theorem all_retained {P : RawPlan M} {B C E D : M.obj} {q : N M}
    (ar : active P (sRank q)) (hk : AllKeys P B C E D q) :
    lo (retainedList P B C E D q) = lo (triples q) ∧
      ∀ i : N M, i < lo (triples q) → look (retainedList P B C E D q) i = i := by
  have et : retainedList P B C E D q = filterIndex P B C E D (sRank q) (tests q) (triples q) := by
    unfold retainedList
    simpa only [retainedInput,lo_cp,hi_cp] using retained_exact
      (P:=P) (B:=B) (C:=C) (E:=E) (D:=D) (q:=retainedInput q) (by simpa only [retainedInput,lo_cp] using ar)
  rw [et]
  exact every_position (fun i => seen_code P B C E (V.const D) (Num.const (sRank q))
    (Num.const (tests q)) (Num.const (triples q)) i) _ hk

/-- Under a common test word containing every key, the true output
row at the same position reveals the old key-position list, old
integer and emitted finite word, without any reordered old row. -/
theorem all_key_readback {P : RawPlan M} {T B C E D : M.obj} {q : N M}
    (ar : active P (sRank q)) (hk : AllKeys P B C E D q) :
    let out := keptRows P T B C E D q
    lo out = lo (triples q) ∧
    ∀ i : N M, i < lo (triples q) →
      let x := look (triples q) i
      let row := look out i
      lo row = key_positions P B C E D (cp (sRank q) (cp (tests q) (lo x))) ∧
      lo (hi row) = lo (hi x) ∧
      hi (hi row) = wordRender P T B C E D (putWord q (hi (hi x))) := by
  obtain ⟨l,rd⟩ := all_retained ar hk
  obtain ⟨m,rows⟩ := kept_rows_read P T B C E D q
  refine ⟨m.trans l,fun i hI => ?_⟩
  have e := rows i (l.symm ▸ hI)
  change lo (look (keptRows P T B C E D q) i) = _ ∧
    lo (hi (look (keptRows P T B C E D q) i)) = _ ∧
    hi (hi (look (keptRows P T B C E D q) i)) = _
  rw [e]
  simp only [renderTriple,entryKeyInput,entryWordInput,entryOld,original,lo_cp,hi_cp,rd i hI,and_self]

theorem position_vectors_decode_key {P : RawPlan M} {B C E D : M.obj} {s U a b j : N M}
    (ar : active P s) (hj : j < lo U)
    (found : symbolAt P B C E D s a = symbolAt P B C E D s (look U j))
    (same : key_positions P B C E D (cp s (cp U a)) = key_positions P B C E D (cp s (cp U b))) :
    symbolAt P B C E D s a = symbolAt P B C E D s b := by
  have occurs := (key_positions_exact P B C E D (cp s (cp U a)) j).mpr
    (by simpa only [eqKey,lo_cp,hi_cp] using And.intro hj (And.intro ar found))
  rw [same] at occurs
  have rd := (key_positions_exact P B C E D (cp s (cp U b)) j).mp occurs
  have both : active P s ∧ symbolAt P B C E D s b = symbolAt P B C E D s (look U j) := by
    simpa only [eqKey,lo_cp,hi_cp] using rd.2
  exact found.trans both.2.symm

end IU4101AllKeysRetained
