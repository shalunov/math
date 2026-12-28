import SharpActualRankMapStocks
import SharpTruthSchedule

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}} {κ H : M.obj}
variable (h : Inaccessible M κ) (v : levels M κ H)
local notation "V" => rankModel h v

/-- Actual child edges in the rank domain have no hidden ambient
targets. All three primitive Tarski clauses therefore agree on the
same old tables and every actual internally coded node. -/
theorem sharp_actual_rank_tarski_step (A L R Q B S p : (V).obj) :
    sharpTruthStep V A L R Q B S p ↔
      sharpTruthStep M A.val L.val R.val Q.val B.val S.val p.val := by
  unfold sharpTruthStep
  apply or_congr Iff.rfl
  apply or_congr
  · constructor
    · rintro ⟨a,b,l,r,imp⟩
      exact ⟨a.val,b.val,l,r,imp⟩
    · rintro ⟨a,b,l,r,imp⟩
      let a' : (V).obj := ⟨a,RankSets.pair_range_in h v L l⟩
      let b' : (V).obj := ⟨b,RankSets.pair_range_in h v R r⟩
      exact ⟨a',b',l,r,imp⟩
  · apply and_congr Iff.rfl
    constructor
    · intro vals t arc
      let t' : (V).obj := ⟨t,RankSets.pair_range_in h v B arc⟩
      exact vals t' arc
    · intro vals t arc
      exact vals t.val arc

/-- Keep the very same complete original internal truth table in the
rank interpretation and the ambient one. This transports every
quantified child in the actual supplied graph. -/
theorem sharp_actual_rank_tarski_table (D A L R Q B S : (V).obj)
    (table : ∀ p : (V).obj, (V).mem p S ↔
      (V).mem p D ∧ sharpTruthStep V A L R Q B S p) :
    ∀ p, M.mem p S.val ↔ M.mem p D.val ∧
      sharpTruthStep M A.val L.val R.val Q.val B.val S.val p := by
  have tr := v.trans h.1.1 (at_top _ _)
  intro p
  constructor
  · intro s
    let p' : (V).obj := ⟨p,tr _ S.property _ s⟩
    obtain ⟨d,t⟩ := (table p').mp s
    exact ⟨d,(sharp_actual_rank_tarski_step h v A L R Q B S p').mp t⟩
  · rintro ⟨d,t⟩
    let p' : (V).obj := ⟨p,tr _ D.property _ d⟩
    exact (table p').mpr ⟨d,(sharp_actual_rank_tarski_step h v A L R Q B S p').mpr t⟩

end IU13B2.Dyadic.InternalTree.Loom
