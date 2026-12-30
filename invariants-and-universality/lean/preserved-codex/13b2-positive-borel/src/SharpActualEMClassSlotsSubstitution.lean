import SharpActualEMClassSlots
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I : V.obj → Prop}
  {A P K : V.obj} {v : Nat → V.obj}

private def emGrammarEnv (v : Nat → V.obj) (r k : Nat) (s : Nat → V.obj) (j : Nat) :=
  if r ≤ j ∧ j < k ∧ j ≠ r+8 then v (j-r) else s j

private theorem emGrammarBind (hv : ∀ n, n ≠ 8 → emClassName V I (v n))
    (r : Nat) (f : Formula) (k : Nat) :
    emClassGD V I (fun s => sharpClassSat V.mem I (emGrammarEnv v r k s) f) := by
  induction k with
  | zero =>
    refine ⟨f,fun s _ => ?_⟩
    have e : emGrammarEnv v r 0 s = s := by funext j; simp [emGrammarEnv]
    simp only [e]
  | succ k ih =>
    by_cases insert : r ≤ k ∧ k ≠ r+8
    · apply (ih.bindName k (hv (k-r) (by omega))).congr
      intro s _
      have e : emGrammarEnv v r k (fun j => if j = k then v (k-r) else s j) =
          emGrammarEnv v r (k+1) s := by
        funext j
        unfold emGrammarEnv
        by_cases eq : j = k
        · subst j
          simp [insert.1,insert.2]
        simp only [ite_eq_right eq]
        have q : j < k+1 ↔ j < k := by omega
        simp only [q]
      rw [e]
    · apply ih.congr
      intro s _
      have e : emGrammarEnv v r k s = emGrammarEnv v r (k+1) s := by
        funext j
        unfold emGrammarEnv
        have q : (r ≤ j ∧ j < k ∧ j ≠ r+8) ↔ (r ≤ j ∧ j < k+1 ∧ j ≠ r+8) := by omega
        simp only [q]
      rw [e]

/-- Keep the first r original variables and read the mark from
variable m. All other grammar parameters are eliminated from f.
The resulting formula works for arbitrary inner assignments. -/
theorem sharp_actual_em_class_slots_in {B : V.obj} (p : V.Product V.omega V.omega P)
    (stock : sharpEMPaddedCodes V P (v 0)) (g : SharpEMGrammarAt V A v K)
    (vc : ∀ n, sharpLiteralConstructible V B (v n)) (r m : Nat) (f : Formula) :
    ∃ φ : Formula, ∀ s : Nat → V.obj, (∀ j, sharpLiteralConstructible V B (s j)) →
      s m = A → (sharpClassSat V.mem (sharpLiteralConstructible V B) s φ ↔
        sharpClassSat V.mem (sharpLiteralConstructible V B)
          (fun j => if j < r then s j else v (j-r)) f) := by
  have hv := sharp_actual_em_class_slot_names (sharp_actual_em_inner_zf V B) p stock g vc
  let ρ := fun j => if j = r+8 then m else j
  obtain ⟨φ,hφ⟩ := (emGrammarBind hv r f (sharpFreeBound f)).pull ρ
  refine ⟨φ,fun s hs mark => (hφ _ hs).trans (sharp_finite_free_vars _ _ _ _ _ ?_)⟩
  intro j hj
  unfold emGrammarEnv
  by_cases fr : j < r
  · rw [ite_eq_right (by omega : ¬ (r ≤ j ∧ j < sharpFreeBound f ∧ j ≠ r+8)),ite_eq_left fr]
    exact congrArg s (ite_eq_right (by omega : j ≠ r+8))
  rw [ite_eq_right fr]
  by_cases mj : j = r+8
  · subst j
    simp [Function.comp_apply,ρ,g.marked,mark]
  · exact ite_eq_left ⟨Nat.le_of_not_gt fr,hj,mj⟩


theorem sharp_actual_em_class_slots_substitution (p : V.Product V.omega V.omega P)
    (stock : sharpEMPaddedCodes V P (v 0)) (g : SharpEMGrammarAt V A v K)
    (vc : ∀ n, sharpLiteralConstructible V A (v n)) (r m : Nat) (f : Formula) :
    ∃ φ : Formula, ∀ s : Nat → V.obj, (∀ j, sharpLiteralConstructible V A (s j)) →
      s m = A → (sharpClassSat V.mem (sharpLiteralConstructible V A) s φ ↔
        sharpClassSat V.mem (sharpLiteralConstructible V A)
          (fun j => if j < r then s j else v (j-r)) f) :=
  sharp_actual_em_class_slots_in p stock g vc r m f

end IU13B2.Dyadic.InternalTree.Loom
