import CohenPacket1634
import ReadSignal1634

/-! Evaluate a fixed real decoder on two Cohen inputs. Its output is
the appropriate real from the enumeration of Cohen names. Every
piece of the proof is local in the preceding graph forcing. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Borel
open Cardinal Order Set EastonGround IU1631 IU1632
universe u
variable {P : Type u} [Preorder P]
local notation "V" => C K2
local notation "B" => PosetRO P
local notation "W" => RealName (Both P K2)
local notation "J" => Index B (C K2)

def readPacket (e : Alphabet.{u}) (d : V → Packet.{u}) (H : V → V → B)
    (v : V → W) (x y : V) : W :=
  readSignal e (max (d x).2.1 (d y).2.1) (fun n => H ((d x).2.2 n) ((d y).2.2 0)) v

theorem packetCell (e : Alphabet.{u}) (d : V → Packet.{u}) (H : V → V → B)
    (v r : V → W) (hr : ∀ i j, i ≠ j → equal (r i) (r j) = ⊥)
    (b c A : J) (f : ℕ → J) (g R S : J) (w : W)
    (hw : ∀ a, leftLift (Add K2) (A.piece a) ≤ equal w (v a))
    (hR : ∀ x, R.piece x ≠ ⊥ → R.piece x ≤ b.piece (d x).2.1 ∧
      ∀ n, R.piece x ≤ (f n).piece ((d x).2.2 n))
    (hS : ∀ y, S.piece y ≠ ⊥ → S.piece y ≤ c.piece (d y).2.1 ∧
      S.piece y ≤ g.piece ((d y).2.2 0))
    (hm : ∀ k l a, b.piece k ⊓ A.piece a ≠ ⊥ → c.piece l ⊓ A.piece a ≠ ⊥ → a ≤ max k l)
    (p : B) (h : p ≤ equal (fun n => cell H (f n) g) (request e b c A)) :
    leftLift (Add K2) p ≤ equal
      (extendSquare r (readPacket e d H v)
        (blend (leftIndex (Add K2) R) r) (blend (leftIndex (Add K2) S) r)) w := by
  let t := leftIndex (P := P) (K := C K2) (Add K2)
  rw [← inf_top_eq (leftLift _ p), ← (t R).total, inf_iSup_eq]
  refine iSup_le fun x => ?_
  rw [← inf_top_eq (_ ⊓ _), ← (t S).total, inf_iSup_eq]
  refine iSup_le fun y => ?_
  rw [← inf_top_eq ((_ ⊓ _) ⊓ _), ← (t A).total, inf_iSup_eq]
  refine iSup_le fun a => ?_
  let q := p ⊓ R.piece x ⊓ S.piece y ⊓ A.piece a
  change leftLift (Add K2) q ≤ _
  by_cases hq : q = ⊥
  · rw [hq,leftLift_bot]; exact bot_le
  have hx : q ≤ R.piece x := inf_le_left.trans (inf_le_left.trans inf_le_right)
  have hy : q ≤ S.piece y := inf_le_left.trans inf_le_right
  have ha : q ≤ A.piece a := inf_le_right
  have hn {u : B} (h : q ≤ u) : u ≠ ⊥ := fun k => hq (bot_unique (h.trans_eq k))
  obtain ⟨hb,hf⟩ := hR x (hn hx)
  obtain ⟨hc,hg⟩ := hS y (hn hy)
  have mk := hm _ _ a (hn (le_inf (hx.trans hb) ha)) (hn (le_inf (hy.trans hc) ha))
  have hw' := (leftLift_mono (Add K2) ha).trans (hw a)
  refine eq_trans ((leftLift_mono (Add K2) (le_inf hx hy)).trans
      (blendedEvaluation r hr _ (t R) (t S) x y)) (eq_trans ?_ (eq_rev hw'))
  exact readObservation e v H b c A f g (d x).2.2 ((d y).2.2 0) _ _ a mk q
    (hx.trans hb) (hy.trans hc) ha (fun n => hx.trans (hf n)) (hy.trans hg)
    (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans h)))

end IU1634.Borel
end
#print axioms IU1634.Borel.packetCell
