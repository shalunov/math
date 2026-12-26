import IU221CoverSyntax
open IU16410 IU823FO IU821FO IU821FO.Uniform IU222FO IU221FO
noncomputable section
namespace IU221FO.Syntax
universe u
open Classical
set_option maxHeartbeats 3800000
set_option maxRecDepth 6500
variable {f g h l w : ∀ M : Model.{u}, E M → M.obj}
variable {i j : ∀ M : Model.{u}, E M → N M}
variable {x y : ∀ M : Model.{u}, E M → Real M}

theorem fairConj {p : ∀ M : Model.{u}, E M → Prop}
    (a : T f) (b : T g) (c : R x) (d : U p) :
    U fun M s => SitesOnly (f M s) (g M s) (x M s) ∧
      ProductOpen (f M s) (g M s) (x M s) ∧
      FairBound (f M s) (g M s) (x M s) ∧ p M s :=
  ((fairCode a b c).and d).change fun _ _ =>
    ⟨fun ⟨⟨q,t,k⟩,z⟩ => ⟨q,t,k,z⟩,fun ⟨q,t,k,z⟩ => ⟨⟨q,t,k⟩,z⟩⟩

/-- The instance before its outer index quantifier, interpreted without
using the truth of the implication or any choice of model parameters. -/
def Claim (M : Model.{u}) (I : M.obj) :=
  CountableIn M I → ∀ e, Numbered M I e →
    ∀ a, IU222FO.Rows M I a → ∀ Y, Partition M Y → ∀ F, Into M I Y F →
      Head M I a Y F (TypicalFair I e) ∧ Head M I a Y F (TypicalCategory I e)

theorem claimCode : U.{u} fun M s => Claim M (s 0) := by
  unfold Claim Head TypicalFair TypicalCategory Agrees
  repeat' first
   | with_reducible apply fairConj
   | with_reducible apply sitesCode
   | with_reducible apply openCode
   | with_reducible apply denseCode
   | with_reducible apply retainCode
   | with_reducible apply drawCode
   | with_reducible apply intoCode
   | with_reducible apply finiteCode
   | with_reducible apply countCode
   | with_reducible apply numberedCode
   | with_reducible apply partitionCode
   | ucover1

theorem claimFormula :
    ∃ φ : Formula, Scoped 1 φ ∧ ∀ (M : Model.{u}) (s : E M),
      φ.holds M.mem s ↔ Claim M (s 0) := by
  obtain ⟨φ,h⟩ := claimCode.{u}
  exact ⟨ren (fun _ => 0) φ,ren_scoped _ _ (fun _ => Nat.zero_lt_succ _) _,
    fun M s => (ren_holds M s _ φ).trans (h _ _)⟩
end IU221FO.Syntax

namespace IU221FO
universe u

def headBody.{v} : Formula := Classical.choose Syntax.claimFormula.{v}
def sentence.{v} : Formula := .imp (.all gameBody.{v}) (.all headBody.{v})

theorem sentence_closed : Scoped 0 sentence.{u} :=
  ⟨(Classical.choose_spec gameFormula.{u}).1,(Classical.choose_spec Syntax.claimFormula.{u}).1⟩

theorem head_body_iff (M : Model.{u}) (s : E M) (I : M.obj) :
    headBody.{u}.holds M.mem (push I s) ↔ Syntax.Claim M I :=
  (Classical.choose_spec Syntax.claimFormula.{u}).2 M (push I s)

theorem heads_iff (M : Model.{u}) (s : E M) :
    (Formula.all headBody.{u}).holds M.mem s ↔ IU221FO.Printed M :=
  forall_congr' (head_body_iff M s)

theorem sentence_iff (M : Model.{u}) (s : E M) :
    sentence.{u}.holds M.mem s ↔ (RawAD M → IU221FO.Printed M) :=
  imp_congr (raw_games_iff M s) (heads_iff M s)

theorem sentence_holds (M : Model.{u}) (s : E M) :
    sentence.{u}.holds M.mem s :=
  (sentence_iff _ _).mpr (printed_221 M)
end IU221FO
