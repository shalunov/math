import AnswerDefs
import BinaryOmissionTableExact
import UnequalAxesFoundationsExact

universe u

namespace InvariantsUniversality.FixedMoving
open Cardinal Order InvariantsUniversality.MissingColors
open InvariantsUniversality.OmittedGraph InvariantsUniversality.UnequalAxes

/-- The smaller input square, with the full host palette on both labels and output. -/
def RadiusObstruction (k : Cardinal.{u}) : Prop :=
  ∀ F : Label k → Label k → Label k,
    ∃ A : Label (succ k.ord.cof) → Label (succ k.ord.cof) → Label k,
      ¬ ∃ a b : Label (succ k.ord.cof) → Label k, ∀ x y, F (a x) (b y) = A x y

/-- Corollary 16.4.3(a). Apply the published omission theorem at the
successor of the cofinality. A retraction turns an omitted small guest
into an omitted guest on the full square. -/
theorem singular_square {k : Cardinal.{u}} (hk : k.IsSingular) :
    succ k.ord.cof < k ∧ RadiusObstruction k ∧ ¬ Sierpinski (Label k) := by
  have small := hk.isSuccLimit.succ_lt hk.cof_ord_lt
  have homit : RadiusObstruction k := exists_omitted_square_table hk.aleph0_le (cof_infinite hk)
  refine ⟨small, homit, ?_⟩
  rintro ⟨F, hF⟩
  obtain ⟨A, hA⟩ := homit F
  let R := Label (succ k.ord.cof)
  have hR : #R = succ k.ord.cof := label_card _
  let _ : Nonempty R := mk_ne_zero_iff.mp
    (hR.symm ▸ (aleph0_pos.trans_le ((cof_infinite hk).trans (le_succ _))).ne')
  obtain ⟨e⟩ : Nonempty (R ↪ Label k) :=
    (Cardinal.le_def _ _).mp (hR.trans_le (small.le.trans_eq (label_card k).symm))
  let r := Function.invFun e
  have hr : Function.LeftInverse r e := Function.leftInverse_invFun e.injective
  obtain ⟨a, b, h⟩ := hF (fun x y => A (r x) (r y))
  exact hA ⟨a ∘ e, b ∘ e, fun x y => by simpa only [Function.comp_apply, hr x, hr y] using h (e x) (e y)⟩

end InvariantsUniversality.FixedMoving
