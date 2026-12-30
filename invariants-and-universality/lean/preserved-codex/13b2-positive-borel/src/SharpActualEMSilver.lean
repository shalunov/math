import B2IndexedSupply
import SharpActualEMBinaryFold

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000

open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Use precisely the binary relation of WeftSilver. The equations for
the target constructors follow by reduction of the receiver's silverCode. -/
def sharpEMSilverTarget :
    SharpEMBinaryTarget (SilverLanguage.BoundedFormula (Fin 2)) where
  equal := fun i j => .equal (.var i) (.var j)
  member := fun i j =>
    .rel (⟨rfl⟩ : SilverLanguage.Relations 2)
      (fun t : Fin 2 => .var (if t.val = 0 then i else j))
  falsum := .falsum
  implies := fun p q => .imp p q
  bind := fun p => .all p
  code := fun p a b => silverCode p a b
  grow := fun b => Fin.snoc (Nat.succ ∘ b) 0
  fresh := by intros; simp only [Fin.snoc_last]
  old := by intros; simp only [Fin.snoc_castSucc,Function.comp_apply]
  code_equal := by intros; rfl
  code_member := by intros; rfl
  code_falsum := by intros; rfl
  code_implies := by intros; rfl
  code_bind := by intros; rfl

/-- Specify a two-slot assignment for every free de Bruijn index. -/
def sharpEMSilverWith (r : Nat → Fin 2) (f : Formula) : SilverLanguage.Formula (Fin 2) :=
  sharpEMSilverTarget.compile r f

/-- Slot zero is the proposed set and every other free slot is the
witness, exactly as in WeftEvery.silver_binary. -/
def sharpEMSilver (f : Formula) : SilverLanguage.Formula (Fin 2) :=
  sharpEMSilverWith (sharpEMBinaryPad 1) f

/-- Syntactic readback works for any choice of the receiver's free slots.
It therefore covers both the ordinary and the reversed forcing code. -/
theorem sharp_actual_em_silver_code (r : Nat → Fin 2) (f : Formula) (a : Fin 2 → Nat) :
    silverCode (sharpEMSilverWith r f) a Fin.elim0 = sharpRename (a ∘ r) f :=
  sharpEMSilverTarget.read_compile r f a Fin.elim0

theorem sharp_actual_em_silver_binary (f : Formula) :
    silverBinary (sharpEMSilver f) = sharpRename (Fin.val ∘ sharpEMBinaryPad 1) f :=
  sharp_actual_em_silver_code _ _ _

theorem sharp_actual_em_silver_reversed (f : Formula) :
    silverReversed (sharpEMSilver f) = sharpRename (![1,0] ∘ sharpEMBinaryPad 1) f :=
  sharp_actual_em_silver_code _ _ _

theorem sharp_actual_em_silver_with (V : ZFCModel.{0}) (r : Nat → Fin 2)
    (f : Formula) (x y : V.obj) :
    silverAt V (sharpEMSilverWith r f) x y ↔
      f.holds V.mem (fun i => push x (V.env y) (r i).val) :=
  (silver_binary (V := V) (sharpEMSilverWith r f) x y).symm.trans
    (sharpEMSilverTarget.holds_compile r f Fin.val Fin.elim0 V.mem (push x (V.env y)))

theorem sharp_actual_em_silver_at (V : ZFCModel.{0}) (f : Formula) (x y : V.obj) :
    silverAt V (sharpEMSilver f) x y ↔ f.holds V.mem (push x (V.env y)) :=
  (silver_binary (V := V) (sharpEMSilver f) x y).symm.trans
    (sharpEMSilverTarget.holds_binary V f x y Fin.elim0)

theorem sharp_actual_em_silver_at_pad_x (V : ZFCModel.{0}) (f : Formula) (x y : V.obj) :
    silverAt V (sharpEMSilverWith (sharpEMBinaryPad 0) f) x y ↔
      f.holds V.mem (push x (push y (V.env x))) :=
  (silver_binary (V := V) (sharpEMSilverWith (sharpEMBinaryPad 0) f) x y).symm.trans
    (sharpEMSilverTarget.holds_binary_pad_x V f x y Fin.elim0)

theorem sharp_actual_em_silver_every (V : ZFCModel.{0}) (f : Formula) :
    silverHolds V (silverEvery (sharpEMSilver f)) ↔
      ∀ x, ∃ y, f.holds V.mem (push x (V.env y)) := by
  rw [silver_every]
  exact forall_congr' fun x => exists_congr fun y => sharp_actual_em_silver_at V f x y

/-- Expose the exact two remaining mathematical obligations for the same
formula. Neither direction supplies the required indiscernibles. -/
theorem sharp_actual_em_silver_ground (V : ZFCModel.{0}) (f : Formula) :
    witnessesToTails V (sharpEMSilver f) ↔
      ∀ B b, V.Ordinal b → V.sub B b → ∀ w, f.holds V.mem (push B (V.env w)) →
        ∃ J, groundGood V B J := by
  unfold witnessesToTails
  simp only [sharp_actual_em_silver_at]

theorem sharp_actual_em_silver_marked (V : ZFCModel.{0}) (f : Formula) :
    validateMarked V (sharpEMSilver f) ↔
      ∀ x α X R β d B T u J, Marked V α X R β d B T u x →
        sharpLiteralConstructible V B x →
        forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β →
        ∃ y, f.holds V.mem (push x (V.env y)) := by
  unfold validateMarked
  simp only [sharp_actual_em_silver_at]

end IU13B2.Dyadic.InternalTree.Loom
