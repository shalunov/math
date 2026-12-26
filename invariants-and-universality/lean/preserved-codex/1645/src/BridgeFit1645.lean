import Bridge1645
import Ambient1645

/-! Extend the membership pieces of each ordinal to a global section
using the group identity elsewhere. The bridge then moves the resulting
global diagram, and mixing gives a map on every locally typed name. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631 IU1632
universe u
variable {B D X I : Type u} [CompleteBooleanAlgebra B] {a κ : Cardinal.{u}}

namespace GroupName
variable (G : GroupName B a)

def clipped (i : Color a) : Val B a :=
  Pad.cut (G.carrier (Test.atom i)) (Test.atom i) G.unit

theorem clipped_mem (h : G.Laws ⊤) (i : Color a) : G.has ⊤ (G.clipped i) := by
  apply Pad.split (G.carrier (Test.atom i))
  · exact h.ext _ le_top (Test.atom i) _ inf_le_right
      (inf_le_right.trans ((Pad.cut_on _ _ _).trans_eq (Index.agree_symm _ _)))
  · exact h.ext _ le_top G.unit _ (le_top.trans h.unit_mem)
      (inf_le_right.trans ((Pad.cut_off _ _ _).trans_eq (Index.agree_symm _ _)))

theorem clipped_eq (h : G.Laws ⊤) {p : B} {z : Val B a} {i : Color a}
    (hz : G.has p z) (he : p ≤ z.piece i) : p ≤ z.agree (G.clipped i) := by
  rw [← Test.atom_at] at he
  have hm := h.ext p le_top z _ hz he
  exact Test.trans he (hm.trans ((Pad.cut_on _ _ _).trans_eq (Index.agree_symm _ _)))

end GroupName

namespace Bridge
variable [Group X] {c : Palette B D X κ} {x : Src B a X} {F : (I → X) → X}
  (b : Bridge c x F) (hc : c.Closed) (G : GroupName B a) (h : G.Laws ⊤)
  (slot : Color a → Color a) (f : Ultra B → Val B a → X)
  (hf : ∀ U, SectionMap U G (f U)) (he : ∀ U i, x U (slot i) = f U (G.clipped i))

theorem byPiece (p : B) (z : Val B a) {t : B}
    (k : ∀ r ≤ p, ∀ i, r ≤ z.piece i → r ≤ t) : p ≤ t :=
  TG.casesName (Equiv.refl (Color a)) p z fun r hr i hi => k r hr i hi.piece

include h hf he in
theorem eq_piece {p : B} {z w : Val B a} {i j : Color a}
    (hz : G.has p z) (hw : G.has p w) (hi : p ≤ z.piece i) (hj : p ≤ w.piece j) :
    p ≤ z.agree w ↔ p ≤ (b.send slot z).agree (b.send slot w) := by
  have ht := b.atPiece slot hi
  have hu := b.atPiece slot hj
  have h₁ := G.clipped_eq h hz hi
  have h₂ := G.clipped_eq h hw hj
  have hm : c.v.eqv (b.y (slot i)) (b.y (slot j)) = (G.clipped i).agree (G.clipped j) := by
    apply b.eq
    intro U
    rw [he,he]
    exact (hf U).eq _ _ (G.clipped_mem h i) (G.clipped_mem h j)
  constructor
  · intro hg
    apply ht.le hu
    rw [hm]
    exact (le_inf le_rfl hg).trans (Test.congr_le h₁ h₂)
  · intro hg
    have hh := c.v.trans (c.v.rev ht.eq) (c.v.trans (hg.trans (c.decode_congr _ _)) hu.eq)
    rw [hm] at hh
    exact Test.trans h₁ (Test.trans hh (h₂.trans_eq (Index.agree_symm _ _)))

include hc h hf he in
theorem mul_piece {p : B} {z w : Val B a} {i j k : Color a}
    (hz : G.has p z) (hw : G.has p w) (hi : p ≤ z.piece i) (hj : p ≤ w.piece j)
    (hk : p ≤ (G.mul z w).piece k) :
    p ≤ (b.send slot (G.mul z w)).agree (c.group.mul (b.send slot z) (b.send slot w)) := by
  have ht := b.atPiece slot hi
  have hu := b.atPiece slot hj
  have hv := b.atPiece slot hk
  have h₁ := G.clipped_eq h hz hi
  have h₂ := G.clipped_eq h hw hj
  have h₃ := G.clipped_eq h (h.mul_mem _ le_top _ _ hz hw) hk
  have hm := Test.trans (h₃.trans_eq (Index.agree_symm _ _))
    (h.mul_congr _ le_top _ _ _ _ hz hw h₁ h₂)
  apply hv.le (ht.mul hu hc)
  apply b.mul
  intro U hp
  rw [he,he,he, ← (hf U).mul _ _ (G.clipped_mem h i) (G.clipped_mem h j)]
  exact ((hf U).eq _ _ (G.clipped_mem h k)
    (h.mul_mem _ le_rfl _ _ (G.clipped_mem h i) (G.clipped_mem h j))).mp (U.up hm hp)

include hc h hf he in
theorem embeds : G.embedsBy c.group ⊤ (b.send slot) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro q _ z _
    exact byPiece q z fun _ _ _ hi => (b.atPiece slot hi).mem
  · intro q _ z w hz hw
    constructor
    · intro hg
      refine byPiece q z fun p hp i hi => byPiece p w fun r hr j hj => ?_
      have hq := hr.trans hp
      exact (b.eq_piece G h slot f hf he (hq.trans hz) (hq.trans hw)
        (hr.trans hi) hj).mp (hq.trans hg)
    · intro hg
      refine byPiece q z fun p hp i hi => byPiece p w fun r hr j hj => ?_
      have hq := hr.trans hp
      exact (b.eq_piece G h slot f hf he (hq.trans hz) (hq.trans hw)
        (hr.trans hi) hj).mpr (hq.trans hg)
  · intro q _ z w hz hw
    refine byPiece q z fun p hp i hi => byPiece p w fun r hr j hj =>
      byPiece r (G.mul z w) fun s hs k hk => ?_
    have hq := (hs.trans hr).trans hp
    exact b.mul_piece hc G h slot f hf he (hq.trans hz) (hq.trans hw)
      ((hs.trans hr).trans hi) (hs.trans hj) hk
  · refine byPiece ⊤ G.unit fun p hp i hi => ?_
    apply (b.atPiece slot hi).le hc.unit
    apply b.one
    intro U hu
    rw [he, ← (hf U).unit]
    have hu' := G.clipped_eq h (hp.trans h.unit_mem) hi
    exact ((hf U).eq _ _ (G.clipped_mem h i) h.unit_mem).mp
      (U.up (hu'.trans_eq (Index.agree_symm _ _)) hu)

end Bridge
end IU1645
end

#print axioms IU1645.GroupName.clipped_mem
#print axioms IU1645.GroupName.clipped_eq
#print axioms IU1645.Bridge.embeds
