import IU13BMountReplyBundle
import IU13BMountReplyStill
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

theorem middle (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (fix : Still M f r₁) (bx : Holds p₀ h₀ r₁ X) :
    M.app f (NodeCode.offered M h₀ r₁) = (NodeCode.offered M (M.app f h₀) (shiftAnswer M f r₁ w)) := by
  have a := bx.m18
  unfold NodeCode.offered at a
  have b := (ordered_parts tx a).2
  have c := (ordered_parts tx b).2
  unfold IU13B1.NativeGstar.IITriple at a b c
  have d := (ordered_parts tx c).2
  unfold NodeCode.offered IU13B1.NativeGstar.IITriple
  rw [image_ordered el tx tp a,image_ordered el tx tp b,image_ordered el tx tp c,
    image_ordered el tx tp d,fix.one,fix.pointer,fix.word]
  all_goals rfl

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
