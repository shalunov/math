import SharpActualEMCrossRows
import SharpActualEMCrossLevelNames
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {A U i x P r : V.obj} {w : Nat → V.obj}
open EMCrossSyntax

/-- Leave the first k slots untouched and recover the whole parser
from the mark at position k. -/
noncomputable def sharpEMCrossFormula (k : Nat) (φ : Formula) : Formula :=
  substTerms φ (fun n => if n < k then EMCrossSyntax.slot n else constTerm k (sharpEMCrossSlotFormula (n-k)))

theorem sharp_actual_em_cross_formula (p : V.Product V.omega V.omega P)
    (stock : sharpEMPaddedCodes V P (w 0)) (g : SharpEMGrammarAt V A w r)
    (d : SharpEMNameDomain V A w U) (k : Nat) (φ : Formula) (s v : Nat → V.obj)
    (su : ∀ n, V.mem (s n) U) (sk : s k = A)
    (before : ∀ n, n < k → s n = v n) (after : ∀ n, v (n+k) = w n) :
    sharpClassSat V.mem (fun t => V.mem t U) s (sharpEMCrossFormula k φ) ↔
      sharpClassSat V.mem (fun t => V.mem t U) v φ := by
  let t (n : Nat) : (Nat → V.obj) → V.obj := if n < k then fun a => a n else fun _ => w (n-k)
  let l (n : Nat) := if n < k then EMCrossSyntax.slot n else constTerm k (sharpEMCrossSlotFormula (n-k))
  have ht (n : Nat) : EMCrossSyntax.Term V U A k (t n) (l n) := by
    unfold t l
    by_cases h : n < k
    · rw [ite_eq_left h,ite_eq_left h]
      exact term_slot V U A k n
    rw [ite_eq_right h,ite_eq_right h]
    have name : EMCrossSyntax.Name V U A (w (n-k)) (sharpEMCrossSlotFormula (n-k)) :=
      ⟨d.slots _,sharp_actual_em_cross_grammar_slot p stock g d _⟩
    exact name.term k
  have eq : (fun n => t n s) = v := by
    funext n
    unfold t
    by_cases h : n < k
    · rw [ite_eq_left h]
      exact before _ h
    rw [ite_eq_right h]
    have e := after (n-k)
    rw [Nat.sub_add_cancel (Nat.le_of_not_gt h)] at e
    exact e.symm
  exact (subst_sat φ k t l ht s su sk).trans (by rw [eq])

/-- The two free inputs are the ordinal and the mark. The formula
uses the actual parser even for internally nonstandard code lengths. -/
noncomputable def sharpEMCrossLevelFormula : Formula := sharpEMCrossFormula 2 sharpEMLevelSyntax

theorem sharp_actual_em_cross_level (p : V.Product V.omega V.omega P)
    (stock : sharpEMPaddedCodes V P (w 0)) (g : SharpEMGrammarAt V A w r)
    (d : SharpEMNameDomain V A w U)
    (probe : sharpClassSat V.mem (fun z => V.mem z U) w sharpEMCondensationProbe)
    (oi : V.Ordinal i) (iu : V.mem i U) (level : relativeLast V (sharpMarkedDefBase V A) i x) :
    ∀ z, V.mem z U → (sharpClassSat V.mem (fun t => V.mem t U)
      (push z (push i (V.env A))) sharpEMCrossLevelFormula ↔ z = x) := by
  intro z zu
  refine (sharp_actual_em_cross_formula p stock g d 2 sharpEMLevelSyntax
    (push z (push i (V.env A))) (push z (push i w)) ?_ rfl ?_ (fun _ => rfl)).trans
    ((sharp_actual_em_probe_level g d.tr d.slots probe oi iu level).2 z zu)
  · intro n
    rcases n with _|_|n
    · exact zu
    · exact iu
    · exact d.mark
  · intro n hn
    rcases n with _|_|n
    · rfl
    · rfl
    · exact (Nat.not_lt_of_ge (Nat.le_add_left 2 n) hn).elim

end IU13B2.Dyadic.InternalTree.Loom
