import FinalAlgebra1634
import IU1635Complete

/-! Discharge the locked-row producer on the pinned public carriers.
The signed graph branch below is the very graph on which the
intermediate statement lives. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.FaceRead
open Cardinal Order EastonGround EastonBV IU1631 IU1634.Borel
open IU.Model1636 IU.Root.Ch17.JointGroups

abbrev GCH₀ := ∀ a : Cardinal.{0}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a

theorem locked (h : GCH₀) : IU1635.LockedBlock K2.{0} K3 K1 :=
  IU1635.uni_locked_block_complete _ _ _ (lowHyp h)

def M3Result : Prop :=
  PartA.{0} ∧ Nontrivial World ∧ Power World ℵ₀ (ℵ_ 3) ∧
  (∀ x : Fin 4 → C K3.{0},
    (dropAt 0 x 0, dropAt 0 x 1, dropAt 0 x 2) = (x 1,x 2,x 3) ∧
    (dropAt 1 x 0, dropAt 1 x 1, dropAt 1 x 2) = (x 0,x 2,x 3) ∧
    (dropAt 2 x 0, dropAt 2 x 1, dropAt 2 x 2) = (x 0,x 1,x 3) ∧
    (dropAt 3 x 0, dropAt 3 x 1, dropAt 3 x 2) = (x 0,x 1,x 2)) ∧
  ∃ (D : Name World) (F : MapN World 4),
    Four.coversTruth K3 (1 : Cardinal.{0}).ord D = ⊤ ∧ universal4 F

def PlainResult : Prop :=
  BeforeReals.{0} ∧ LastCase.{0} ∧ Display Last.{0} ∧
  binaryRestriction K2 K1 Initial.{0} = ⊥ ∧ binaryRestriction K2 K2 Initial.{0} = ⊥ ∧
  binaryRestriction K2 K1 Last.{0} = ⊥ ∧ binaryRestriction K2 K2 Last.{0} = ⊥ ∧
  (⨆ F : Borel.Decoder Last.{0}, realUniversal F) = ⊥ ∧
  allBorel Last.{0} = ⊥ ∧ someFSigma Last.{0} = ⊥

def GraphResult (g : IU1635.Gates theta nu) (L : IntervalLadderSystem lam nu) : Prop :=
  Intermediate (PosetRO g.Full) L ∧
  CohenFacts g.Full ∧ Nontrivial (Ending g.Full) ∧ Display (Ending g.Full) ∧
  (∃ F : Borel.Decoder (Ending g.Full),
      realUniversal F = ⊤ ∧ strongSquare F ∧ universal4 (alternate F)) ∧
  allBorel (Ending g.Full) = ⊥ ∧ someFSigma (Ending g.Full) = ⊥ ∧
  ∀ (F : Borel.Decoder (Ending g.Full)) (n : ℕ),
    realUniversal F ⊓ bitTest (fun x y => F x y n) = ⊥ ∧
    realUniversal F ⊓ oneBit (fun x y => F x y n) = ⊥

theorem arithmetic_display {B : Type} [CompleteBooleanAlgebra B] (ha : Arithmetic B) :
    Display B := by
  unfold Display
  rw [← k2_eq,← k1_eq,← k3_eq]
  exact ⟨ha.continuum,ha.subsets⟩

theorem plain (h : Receiver.{0}) : PlainResult := by
  have hb : allBorel Last.{0} = ⊥ := bot_unique
    ((show allBorel Last.{0} ≤ ⨆ F : Borel.Decoder Last.{0}, realUniversal F from
      iSup_mono fun _ => inf_le_right).trans_eq h.noRealDecoder)
  exact ⟨h.initial,h.plain,arithmetic_display h.plain.arithmetic,h.initial.binaryRectangle,
    h.initial.binarySquare,h.plain.binaryRectangle,h.plain.binarySquare,h.noRealDecoder,
    hb,bot_unique ((sigma_borel _).trans_eq hb)⟩

theorem graph {g : IU1635.Gates theta nu} {L : IntervalLadderSystem lam nu}
    (hi : Intermediate (PosetRO g.Full) L)
    (hc : CohenFacts g.Full) (hn : Nontrivial (Ending g.Full))
    (hu : ∃ F : Borel.Decoder (Ending g.Full), realUniversal F = ⊤)
    (hb : allBorel (Ending g.Full) = ⊥) : GraphResult g L := by
  obtain ⟨F,hF⟩ := hu
  have hs := square_max hF
  exact ⟨hi,hc,hn,arithmetic_display hc.arithmetic,⟨F,hF,hs,alternate_universal hs⟩,
    hb,bot_unique ((sigma_borel _).trans_eq hb),
    no_single_bit hc.arithmetic.continuum hc.binaryBorel⟩

/-- GCH alone suffices here. In particular the former LockedBlock
argument has been discharged. This does not assert the Fσ extension. -/
theorem actual_comparisons (h : GCH₀) :
    M3Result ∧ PlainResult ∧
      ∃ (g : IU1635.Gates theta nu) (L : IntervalLadderSystem lam nu), GraphResult g L := by
  obtain ⟨r,g,L,hi,hc,hn,hu,hb⟩ := linkedComparisons h (locked h)
  have hp : Power World ℵ₀ (ℵ_ 3) := k3_eq ▸ r.m3.continuum
  exact ⟨⟨r.m3,world_nontrivial,hp,fourProjections,four_real (h _ le_rfl)⟩,
    plain r,g,L,graph hi hc hn hu hb⟩

/-- The chosen graph may come from a successive-extension producer.
This avoids any assumption of uniqueness of the graph or its ladders. -/
theorem graph_at (h : GCH₀) {g : IU1635.Gates theta nu} {L : IntervalLadderSystem lam nu}
    (hs : g.Size) (hc : g.Closed) (hcc : g.CC)
    (hu : IU1635.Universal g.Full (succ nu) g.host)
    (hi : Intermediate (PosetRO g.Full) L) : GraphResult g L := by
  have hp : IU1635.Powers g.Full (succ nu) theta nu := by
    apply Eq.mpr (congrArg (fun k => IU1635.Powers g.Full k theta nu) succ_nu)
    exact ⟨hi.2.1,hi.2.2.1⟩
  obtain ⟨ha,hn,hF,hb⟩ := sameGraphAlternative h (locked h).1 g hs hc hcc hu hp
  exact graph hi ha hn hF hb

end IU1634.FaceRead
