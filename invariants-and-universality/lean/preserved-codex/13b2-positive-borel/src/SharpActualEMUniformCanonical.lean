import SharpActualEMUniformTicket
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
namespace sharpEMUniform

theorem asDef {P : ∀ V : ZFCModel.{0}, (Nat → V.obj) → Prop}
    (h : sharpEMUniform P) (V : ZFCModel.{0}) : V.D (P V) := by
  obtain ⟨p,sat⟩ := h
  exact ⟨p,sat V⟩

theorem orderState (y u r : Nat) :
    sharpEMUniform (fun V s => sharpEMOrderState V (s y) (s u) (s r)) := by
  unfold sharpEMOrderState ZFCModel.Rel Ne
  emUniformD

theorem startOrder (a u r w t : Nat) :
    sharpEMUniform (fun V s => sharpEMStartOrder V (s a) (s u) (s r) (s w) (s t)) := by
  unfold sharpEMStartOrder
  apply either
  · emUniformD
  · apply both
    · emUniformD
    · exact uni_em_successor_def _ _ _ _ _

theorem orderNext (a y z : Nat) :
    sharpEMUniform (fun V s => sharpEMOrderNext V (s a) (s y) (s z)) := by
  unfold sharpEMOrderNext
  repeat first | apply orderState | apply startOrder | apply some | apply both

theorem orderStep (a y z : Nat) :
    sharpEMUniform (fun V s => sharpEMOrderStep V (s a) (s y) (s z)) := by
  unfold sharpEMOrderStep
  repeat first | apply orderNext | apply some | apply neg | apply either | apply both | apply equal

theorem orderHistory (A a J : Nat) :
    sharpEMUniform (fun V s => relativeHistory V (sharpEMOrderStep V (s A)) (s a) (s J)) := by
  unfold relativeHistory relativeHistoryRule
  repeat first | apply orderStep | apply atom | apply atPair | apply graph | apply succEq
               | apply both | apply iff | apply neg | apply imp | apply some | apply every

theorem ordinal (a : Nat) : sharpEMUniform (fun V s => V.Ordinal (s a)) := by
  unfold Sets.Ordinal Sets.isTrans
  emUniformD

theorem canonicalAt (A a U O : Nat) :
    sharpEMUniform (fun V s => V.Ordinal (s a) ∧ sharpEMCanonicalAt V (s A) (s a) (s U) (s O)) := by
  have d : sharpEMUniform (fun V s => V.Ordinal (s a) ∧
      ∃ J, relativeHistory V (sharpEMOrderStep V (s A)) (s a) J ∧
        ∃ Y, V.atPair J (s a) Y ∧ sharpEMOrderState V Y (s U) (s O)) := by
    apply both (ordinal a)
    apply some
    apply both (orderHistory (A+1) (a+1) 0)
    apply some
    exact (atPair 1 (a+2) 0).both (orderState 0 (U+2) (O+2))
  exact d.congr fun _ _ => and_congr_right sharp_actual_em_canonical_at_iff

end sharpEMUniform

/-- One membership formula fixes all choices of the ambient model,
mark, ordinal, level and order graph. No parameter for tickets,
truth or either history occurs among the inputs. -/
theorem sharp_actual_em_canonical_at_uniform (A a U O : Nat) :
    ∃ p : Formula, ∀ (V : ZFCModel.{0}) (s : Nat → V.obj),
      p.holds V.mem s ↔ V.Ordinal (s a) ∧ sharpEMCanonicalAt V (s A) (s a) (s U) (s O) :=
  sharpEMUniform.canonicalAt A a U O

theorem sharp_actual_em_canonical_at_formula :
    ∃ p : Formula, ∀ (V : ZFCModel.{0}) (A a U O : V.obj) (s : Nat → V.obj),
      p.holds V.mem (push A (push a (push U (push O s)))) ↔
        V.Ordinal a ∧ sharpEMCanonicalAt V A a U O := by
  obtain ⟨p,sat⟩ := sharp_actual_em_canonical_at_uniform 0 1 2 3
  exact ⟨p,fun V A a U O s => sat V (push A (push a (push U (push O s))))⟩

end IU13B2.Dyadic.InternalTree.Loom
