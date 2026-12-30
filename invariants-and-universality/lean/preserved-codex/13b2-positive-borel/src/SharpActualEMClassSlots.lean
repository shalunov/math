import SharpActualEMClassSlotsConstants
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I : V.obj → Prop} {A P K : V.obj} {v : Nat → V.obj}

/-- The entire padded grammatical parameter list except for the
predicate itself is definable in the transitive class. The arbitrary
internal naturals used by the parser need no individual names. -/
theorem sharp_actual_em_class_slot_names (zf : SharpActualInnerZF V I)
    (p : V.Product V.omega V.omega P) (stock : sharpEMPaddedCodes V P (v 0))
    (g : SharpEMGrammarAt V A v K) (vc : ∀ n, I (v n)) :
    ∀ n, n ≠ 8 → emClassName V I (v n) := by
  have tr := zf.emClassTransitive
  have sub : ∀ x, emClassName V I x → I x := fun _ h => h.1
  have wh := emClassName.omegaName zf
  have oh := emClassName.tag zf
  have ch := emClassName.ofSlot tr (vc 0) (sharp_actual_em_class_padded_stock_def
    tr sub wh oh (emClassName.children zf) (emClassName.masks zf) p stock)
  intro n ne
  rcases n with _|_|_|_|_|_|_|_|_|_|_|_|n
  · exact ch
  · rw [g.omega]
    exact wh
  · rw [g.zero]
    exact emClassName.zero zf
  · exact emClassName.ofSlot tr (vc 3)
      (sharp_actual_em_class_padded_atom_def tr sub wh oh ch 0 g.el)
  · exact emClassName.ofSlot tr (vc 4)
      (sharp_actual_em_class_padded_atom_def tr sub wh oh ch 1 g.er)
  · exact emClassName.ofSlot tr (vc 5)
      (sharp_actual_em_class_padded_atom_def tr sub wh oh ch 2 g.ml)
  · exact emClassName.ofSlot tr (vc 6)
      (sharp_actual_em_class_padded_atom_def tr sub wh oh ch 3 g.mr)
  · exact emClassName.ofSlot tr (vc 7)
      (sharp_actual_em_class_padded_atom_def tr sub wh oh ch 4 g.mk)
  · exact (ne rfl).elim
  · exact emClassName.ofSlot tr (vc 9)
      (sharp_actual_em_class_padded_child_def tr sub oh ch 5 g.fl)
  · exact emClassName.ofSlot tr (vc 10)
      (sharp_actual_em_class_padded_child_def tr sub oh ch 6 g.fr)
  · exact emClassName.ofSlot tr (vc 11)
      (sharp_actual_em_class_padded_child_def tr sub oh ch 7 g.body)
  · rw [g.tail]
    exact emClassName.zero zf

/-- The only free variable needed is slot zero. The unused tail can
therefore be an arbitrary assignment, even outside the class. -/
theorem sharp_actual_em_class_slots_any (p : V.Product V.omega V.omega P)
    (stock : sharpEMPaddedCodes V P (v 0)) (g : SharpEMGrammarAt V A v K)
    (vc : ∀ n, sharpLiteralConstructible V A (v n)) :
    ∀ n, n ≠ 8 → ∃ φ : Formula, ∀ x, sharpLiteralConstructible V A x →
      ∀ w : Nat → V.obj,
        (sharpClassSat V.mem (sharpLiteralConstructible V A) (push x w) φ ↔ x = v n) := by
  intro n ne
  obtain ⟨_,f,hf⟩ := sharp_actual_em_class_slot_names (sharp_actual_em_inner_zf V A) p stock g vc n ne
  exact ⟨sharpRename (fun _ => 0) f,fun x hx w =>
    (sharp_class_rename _ _ _ _ _).trans (hf _ (fun _ => hx))⟩

theorem sharp_actual_em_class_slots_def (p : V.Product V.omega V.omega P)
    (stock : sharpEMPaddedCodes V P (v 0)) (g : SharpEMGrammarAt V A v K)
    (vc : ∀ n, sharpLiteralConstructible V A (v n)) :
    ∀ n, n ≠ 8 → ∃ φ : Formula, ∀ x, sharpLiteralConstructible V A x →
      (sharpClassSat V.mem (sharpLiteralConstructible V A) (push x (V.env V.empty)) φ ↔ x = v n) := by
  intro n ne
  obtain ⟨φ,hφ⟩ := sharp_actual_em_class_slots_any p stock g vc n ne
  exact ⟨φ,fun x hx => hφ x hx _⟩

end IU13B2.Dyadic.InternalTree.Loom
