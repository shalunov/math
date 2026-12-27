import MixedFamily1636
import MixedCodes1636

/-! All sorts of each guest are padded at its own condition.
The final host satisfies its laws at top, and embeddings hold on
the original conditions without having to shrink them. -/
noncomputable section
namespace IU.Model1636.Mixed
open Cardinal IU1631 IU1632 IU1645 EastonGround DeltaCount
variable {B I J : Type} [CompleteBooleanAlgebra B]

theorem tensor_family [Finite I] [Nonempty I] (hj : #J ≤ lam)
    (p : J → B) (T : J → TensorName B I lam) (ht : ∀ j, (T j).Laws (p j)) :
    ∃ H : TensorName B I lam, H.Laws ⊤ ∧ ∀ j, (T j).embeds H (p j) := by
  let d := Pad.fromLE B uncountable_lam.le le_rfl
  obtain ⟨H,hh,he⟩ := joint uncountable_lam.le hj
    (fun j => d.tensor (p j) (T j)) (fun j => d.tensor_laws (ht j))
  exact ⟨H,hh,fun j => (d.tensor_embeds _ _).compose (he j) le_rfl (ht j)
    (d.tensor_laws (ht j))⟩

theorem group_joint (hj : #J ≤ lam) (L : Law)
    (G : J → GroupName B lam) (hg : ∀ j, L.holds ⊤ (G j)) :
    ∃ H : GroupName B lam, L.holds ⊤ H ∧ ∀ j, ∃ f, (G j).embedsBy H ⊤ f := by
  obtain ⟨M⟩ := groupAmbient (B := B) lam L
  choose f hf using fun j => M.fits (G j) (hg j)
  let gen (k : J × V) (U : Ultra B) := f k.1 U ((G k.1).clipped k.2)
  let F : (Unit → M.X) → M.X := fun _ => 1
  have sz := IU1635.prod_bound uncountable_lam.le hj (show #V ≤ lam from label_card.le)
  obtain ⟨c,hc,hgen⟩ := close uncountable_lam.le sz F gen
  refine ⟨c.group,hc.closed.holds M.law,fun j => ?_⟩
  let b := hc.bridge (fun U i => gen (j,i) U) (fun i => hgen (j,i))
  exact ⟨b.send id,b.embeds hc.closed (G j) (hg j).1 id (f j) (hf j) (fun _ _ => rfl)⟩

theorem group_family (hj : #J ≤ lam) (L : Law)
    (p : J → B) (G : J → GroupName B lam) (hg : ∀ j, L.holds (p j) (G j)) :
    ∃ H : GroupName B lam, L.holds ⊤ H ∧ ∀ j, ∃ f, (G j).embedsBy H (p j) f := by
  let d := Pad.fromLE B uncountable_lam.le le_rfl
  obtain ⟨H,hh,he⟩ := group_joint hj L (fun j => d.group (p j) (G j))
    (fun j => d.group_holds L (hg j))
  refine ⟨H,hh,fun j => ?_⟩
  obtain ⟨f,hf⟩ := he j
  exact ⟨_,(d.group_embeds _ _).compose hf le_rfl (hg j).1 (d.group_laws (hg j).1)⟩
end IU.Model1636.Mixed
