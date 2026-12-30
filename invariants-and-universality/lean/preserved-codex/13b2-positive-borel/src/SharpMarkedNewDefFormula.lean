import SharpMarkedNewDefRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 36000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I : V.obj → Prop}

/-- Slots are S, E, W, U, C, omega, empty, EL, ER, ML, MR, Mk, A, Fl, Fr, Bdy. -/
def sharpNewDefRowSlots : Nat → Nat
  | 0 => 0 | 1 => 4 | 2 => 5 | 3 => 2 | 4 => 1 | 5 => 6 | _ => 7

def sharpBNewStock : Formula :=
  .all (sharpFIff (.mem 0 2) (sharpBMap 0 6 4).compile)

def sharpBNewSupport : SharpBoundedFormula :=
  .allMem 0 (.someMem 5 (.someMem 3 (sharpBOrdered 2 1 0)))

def sharpBNewEquations : SharpBoundedFormula :=
  .allMem 4 (.allMem 2
    (sharpBIff (sharpBPairMember 2 1 0)
      (sharpBDirectStep 1 0 6 3 5 7 8 9 10 11 12 13 14 15 16 17 2)))

def sharpFNewRows : Formula :=
  .all (sharpFIff (.mem 0 3)
    (sharpFAnd (SharpBoundedFormula.allMem 0 (.mem 0 5)).compile
      (sharpBInnerDef.rename sharpNewDefRowSlots).compile))

def sharpFNewDef : Formula :=
  sharpFEx (sharpFEx (sharpFAnd sharpBNewStock
    (sharpFAnd sharpBNewSupport.compile (sharpFAnd sharpBNewEquations.compile sharpFNewRows))))

theorem sharp_bnew_support_sat (s : Nat → V.obj) :
    sharpBNewSupport.sat V s ↔ ∀ p, V.mem p (s 0) →
      ∃ c, V.mem c (s 4) ∧ ∃ a, V.mem a (s 1) ∧ p = V.ordered c a := by
  unfold sharpBNewSupport
  change (∀ p, V.mem p (s 0) → (SharpBoundedFormula.someMem 5 (.someMem 3 (sharpBOrdered 2 1 0))).sat V (push p s)) ↔ _
  simp only [SharpBoundedFormula.sat_someMem]
  refine forall_congr' fun p => imp_congr_right fun _ => exists_congr fun c =>
    and_congr_right fun _ => exists_congr fun a => and_congr_right fun _ => ?_
  exact sharp_bordered_sat _ _ _ _

theorem sharp_bnew_stock_sat (Z : SharpActualInnerZF V I) (s : Nat → V.obj)
    (sc : ∀ k, I (s k)) :
    sharpClassSat V.mem I s sharpBNewStock ↔ ∀ a, I a →
      (V.mem a (s 1) ↔ V.Map a (s 5) (s 3)) := by
  change (∀ a, I a → sharpClassSat V.mem I (push a s)
    (sharpFIff (.mem 0 2) (sharpBMap 0 6 4).compile)) ↔ _
  refine forall_congr' fun a => imp_congr_right fun ac => ?_
  let t := push a s
  have tc (i : Nat) : I (t i) := by
    cases i with | zero => exact ac | succ i => exact sc i
  rw [sharpFIff,sharp_sat_and_class]
  change ((V.mem a (s 1) → sharpClassSat V.mem I t (sharpBMap 0 6 4).compile) ∧
    (sharpClassSat V.mem I t (sharpBMap 0 6 4).compile → V.mem a (s 1))) ↔ _
  rw [(sharpBMap 0 6 4).absolute I Z.transitive t tc,sharp_bmap_sat]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
