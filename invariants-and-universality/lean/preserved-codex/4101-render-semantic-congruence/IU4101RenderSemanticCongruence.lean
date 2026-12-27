import IU4101UpperSemanticPlacement

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101SuccessorDigitBorel IU4101OrdinalAlphabet IU4101UpperSemanticPlacement IU4101RankLabelledDemands
open IU4101RenderedRestrictionWords IU4101SuccessorRenderPrimitives IU4101ActualRankQueries
open IU4101RenderVectors IU4101TwoSortStage IU4102.Native Classical
noncomputable section
namespace IU4101RenderSemanticCongruence
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 70000000
set_option maxRecDepth 17000

def wire (s r U a : N M) := cp s (cp r (cp U a))

theorem wire_code {Γ : Type u} {A : Ctx M Γ} {s r U a : Γ → N M}
    (ds : Num A s) (dr : Num A r) (du : Num A U) (da : Num A a) :
    Num A (fun x => wire (s x) (r x) (U x) (a x)) :=
  ds.cp (dr.cp (du.cp da))

theorem collect_congr {f : M.obj → N M → N M} (df : IU4101FiniteRenderBorel.Internal f)
    (D : M.obj) (x y n : N M) (same : ∀ j : N M, j < n → f D (cp x j) = f D (cp y j)) :
    collect f D x n = collect f D y n := by
  let Q (i : N M) := (∀ j : N M, j < i → f D (cp x j) = f D (cp y j)) →
    collect f D x i = collect f D y i
  have ck : IU823FO.D (base M) (fun t => Q (asN M t)) := by
    let i := Num.norm (V.root M)
    apply IU823FO.D.imp
    · apply IU823FO.D.allN
      let j := Num.norm (V.last (base M))
      exact (j.lt i.up).imp ((df (V.const D) ((Num.const x).cp j)).eq
        (df (V.const D) ((Num.const y).cp j)))
    · exact (collect_code df (V.const D) (Num.const x) i).eq
        (collect_code df (V.const D) (Num.const y) i)
  apply IU823FO.D.ind (r:=Q) ck _ _ n same
  · intro _
    rw [collect_zero df,collect_zero df]
  · intro i ih h
    rw [collect_succ df,collect_succ df,h i (next i),
      ih (fun j hj => h j (IU823FO.trans hj (next i)))]

theorem letter_render_congr {P : RawPlan M} {T B C E D : M.obj} {s r U V a b : N M}
    (sa : active P s) (ra : active P r) (sr : IU4102.succ (rank P.I s) (rank P.I r))
    (similar : SemanticWord P B C E D s U V)
    (equal : symbolAt P B C E D r a = symbolAt P B C E D r b) :
    letterRender P T B C E D (wire s r U a) = letterRender P T B C E D (wire s r V b) := by
  let q := wire s r U a
  let p := wire s r V b
  have aq : Good P (aliasInput q) := by
    simpa only [q,wire,aliasInput,Good,lower,upper,sRank,rRank,lo_cp,hi_cp] using ⟨sa,ra,sr⟩
  have ap : Good P (aliasInput p) := by
    simpa only [p,wire,aliasInput,Good,lower,upper,sRank,rRank,lo_cp,hi_cp] using ⟨sa,ra,sr⟩
  have aliases : letterAlias P B C E D q = letterAlias P B C E D p := by
    unfold letterAlias qualify
    rw [ite_eq_left aq,ite_eq_left ap]
    simp only [q,p,wire,aliasInput,lower,upper,vertex,sRank,rRank,IU4101RenderedRestrictionWords.datum,lo_cp,hi_cp,equal]
  change letterRender P T B C E D q = letterRender P T B C E D p
  unfold letterRender
  rw [aliases]
  congr 1
  have lq : tests q = U := by simp only [q,wire,tests,lo_cp,hi_cp]
  have lp : tests p = V := by simp only [p,wire,tests,lo_cp,hi_cp]
  rw [lq,lp,← similar.1]
  apply collect_congr (cell_code P T B C E)
  intro j hj
  have h (v : N M) (h₁ : sRank v = s) (h₂ : rRank v = r) :
        Good P (cellInput P B C E D (cp v j)) := by
    simpa only [Good,cellInput,lo_cp,hi_cp,lower,upper,h₁,h₂] using ⟨sa,ra,sr⟩
  have cq := h q (by simp only [q,wire,sRank,lo_cp]) (by simp only [q,wire,rRank,lo_cp,hi_cp])
  have cp' := h p (by simp only [p,wire,sRank,lo_cp]) (by simp only [p,wire,rRank,lo_cp,hi_cp])
  unfold cell eval
  rw [ite_eq_left cq,ite_eq_left cp']
  simp only [cellInput,lo_cp,hi_cp,lower,upper,vertex,name,aliases,lq,lp]
  rw [show sRank q = s from (lo_cp _ _),show sRank p = s from (lo_cp _ _),
    show rRank q = r by simp only [q,wire,rRank,hi_cp,lo_cp],
    show rRank p = r by simp only [p,wire,rRank,hi_cp,lo_cp],similar.2 _ hj]

/-- Exact original rendered words, including tags and all raw-test
vectors in both arguments, are insensitive to numeric aliasing.
Both are arbitrary internally finite semantic words at the actual
nominal adjacent ranks. -/
theorem word_render_congr {P : RawPlan M} {T B C E D : M.obj} {s r U V a b : N M}
    (sa : active P s) (ra : active P r) (sr : IU4102.succ (rank P.I s) (rank P.I r))
    (testsEq : SemanticWord P B C E D s U V)
    (wordsEq : SemanticWord P B C E D r a b) :
    wordRender P T B C E D (wire s r U a) = wordRender P T B C E D (wire s r V b) := by
  let q := wire s r U a
  let p := wire s r V b
  change wordRender P T B C E D q = wordRender P T B C E D p
  unfold wordRender
  have dq : IU4101RenderedRestrictionWords.datum q = a := by simp only [q,wire,IU4101RenderedRestrictionWords.datum,hi_cp]
  have dp : IU4101RenderedRestrictionWords.datum p = b := by simp only [p,wire,IU4101RenderedRestrictionWords.datum,hi_cp]
  rw [dq,dp,← wordsEq.1]
  apply collect_congr (letter_of_code P T B C E)
  intro j hj
  simp only [letterOf,lo_cp,hi_cp,dq,dp]
  simp only [q,p,wire,sRank,rRank,tests,lo_cp,hi_cp]
  exact letter_render_congr sa ra sr testsEq (wordsEq.2 j hj)

end IU4101RenderSemanticCongruence
