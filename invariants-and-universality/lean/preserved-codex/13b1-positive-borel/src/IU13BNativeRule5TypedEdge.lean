import IU13BNativeRule5TypedPhase

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000

open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- The original typed II read and the selected triple are returned for
one and the same history. This uses the locally expanded predicates. -/
theorem actual_selected_bank_edge
    (Atoms : GStarAtoms V)
    {PrevT LensT WordsT SubtypesT InputsT H Moves Payload Marks Ranked Length Prev Lens Words
      Subtypes Inputs rankX δ Codes Free Largest Inside Inacc Stretch
      Ranks Top Rank Lang Sats Cells Pairs Real
      Region Languages B hist pkt n l k t u w x s prev lens words subtypes xs i branch WordStock
      κ τ prevD β Low High C₀ T₀ S₀ S₁ g h Tree f Γ v mark : V.obj}
    (tables : Rule5DcpTables V Atoms.types δ Codes Atoms.domain Atoms.arity Payload Free Largest Inside Inacc Stretch Atoms.elastic)
    (cells : V.Product V.omega Top Cells) (pairs : V.Product Ranks (V.power Cells) Pairs)
    (real : V.Rel Atoms.types Pairs Real (NativeRule6RankRealized V V.omega Rank Atoms.arity Lang Payload Sats))
    (ext : V.Rel Atoms.types Atoms.types Atoms.exceeds (NativeActualRankExceeds V Atoms.arity Atoms.domain Rank Real))
    (am : V.Map Atoms.arity Atoms.types V.omega) (pm : V.Map Payload Atoms.types (V.power Codes))
    (auth : ∀ v a b, Atoms.node v a b ↔ ActualPayloadNode V Payload Marks v a b)
    (lengthMap : V.Map Length H V.omega) (prevMap : V.Map Prev H PrevT)
    (lensMap : V.Map Lens H LensT) (wordMap : V.Map Words H WordsT)
    (subtypeMap : V.Map Subtypes H SubtypesT) (inputMap : V.Map Inputs H InputsT)
    (hh : V.mem hist H) (stock : V.mem (V.ordered l (V.ordered t u)) Moves)
    (rp : V.atPair Ranked hist pkt) (frame : RoundFields V pkt n l k t u w x s)
    (ln : V.atPair Length hist n) (pv : V.atPair Prev hist prev)
    (lr : V.atPair Lens hist lens) (wr : V.atPair Words hist words)
    (sr : V.atPair Subtypes hist subtypes) (xr : V.atPair Inputs hist xs)
    (nw : V.mem n V.omega) (lm : V.Map lens n V.omega)
    (wm : V.Map words n WordStock) (sm : V.Map subtypes n Atoms.types)
    (len : V.atPair lens l i) (step : k = V.succ i)
    (om : V.Map (V.app words l) i V.omega) (tm : V.Map t k V.omega)
    (bm : V.Map branch V.omega V.omega)
    (oldRead : V.sub (V.app words l) branch) (newRead : V.sub t branch)
    (xm : V.Map xs n Atoms.X) (ss : V.Map s k Atoms.X) (sread : V.sub s xs)
    (wA : V.atPair Atoms.arity (V.app subtypes l) (V.succ (V.succ i)))
    (wD : V.atPair Atoms.domain (V.app subtypes l) κ)
    (lt : V.mem κ τ) (pd : V.atPair Atoms.domain prev prevD) (growth : V.mem prevD τ)
    (oβ : V.Ordinal β) (νr : V.mem (V.succ β) Ranks)
    (ηr : V.mem (V.succ (V.succ (V.succ β))) Ranks)
    (low : V.sub Low Top) (high : V.sub High Top)
    (newRank : V.atPair Rank (V.succ β) Low)
    (oldRank : V.atPair Rank (V.succ (V.succ (V.succ β))) High)
    (wC : V.atPair Lang (V.app subtypes l) C₀) (wT : V.atPair Payload (V.app subtypes l) T₀)
    (oldSat : V.atPair Sats (V.succ (V.succ (V.succ β))) S₀)
    (newSat : V.atPair Sats (V.succ β) S₁)
    (gm : V.Map g V.omega High) (hm : V.Map h V.omega Low)
    (oldTruth : ∀ c, V.mem c T₀ ↔ V.mem c C₀ ∧ V.atPair S₀ c g)
    (fm : V.Map f k Γ) (old : NativeRule6Tuple V Tree f i β g)
    (new : NativeRule6Tuple V Tree f k β h)
    (stockRead : ∀ d a b, V.mem d δ → V.mem a V.omega → V.sub b Codes → V.mem (token V d a b) Region →
      V.mem (token V d a b) Atoms.types ∧ V.atPair Atoms.domain (token V d a b) d ∧
      V.atPair Atoms.arity (token V d a b) (V.succ a) ∧ V.atPair Payload (token V d a b) b)
    (lmLang : V.Map Lang Atoms.types (V.power Codes))
    (langs : ∀ u d a, V.mem u Atoms.types → V.atPair Atoms.domain u d → V.atPair Atoms.arity u a →
      ∀ p, V.mem p (V.app Lang u) ↔ V.mem p (V.app Languages d) ∧ Rule5FreeInPrefix V Free p a)
    (bmBank : V.Map B δ (V.power Codes)) (td : V.mem τ δ)
    (truth : ∀ p, V.mem p (V.app B τ) ↔ V.mem p (V.app Languages τ) ∧ V.atPair S₁ p h)
    (selected : ∀ b, (∀ p, V.mem p b ↔ V.mem p (V.app B τ) ∧
      Rule5FreeInPrefix V Free p (V.succ (V.succ k))) → u = token V τ (V.succ k) b)
    (bound : ∀ b, V.sub b (V.app B τ) → V.mem (token V τ (V.succ k) b) Region)
    (marked : V.atPair Marks (V.ordered s t) mark) (reg : V.mem mark (V.app Languages τ))
    (markFree : Rule5FreeInPrefix V Free mark (V.succ (V.succ k)))
    (nodeRead : V.atPair S₁ mark h ↔ V.mem (V.ordered v (V.ordered k t)) Tree)
    (node : V.mem (V.ordered v (V.ordered k t)) Tree)
    (tests : Rule5Tests V Free (V.succ k) (V.app Languages τ) S₁ h Largest Inside Inacc Stretch) :
    ∃ A, V.Rel H Moves A (CodedHistoryII V V.omega V.empty Atoms.X Atoms.types Atoms.arity
      Atoms.domain Atoms.elastic Atoms.root Atoms.exceeds Payload Marks Ranked
      Length Prev Lens Words Subtypes Inputs rankX) ∧
      OriginalIIRowRead V Atoms hist Moves A Ranked Length rankX (V.app Prev hist)
        (V.app Lens hist) (V.app Words hist) (V.app Subtypes hist) (V.app Inputs hist) ∧
      V.atPair A hist (IITriple V l t u) := by
  obtain ⟨A,phase,row⟩ := actual_original_phase_A Atoms (Moves := Moves)
    (Ranked := Ranked) (rankX := rankX) pm auth lengthMap prevMap lensMap wordMap subtypeMap inputMap
  refine ⟨A,phase,row _ hh,?_⟩
  exact selected_bank_edge tables cells pairs real ext phase am pm hh stock rp frame
    ln pv lr wr sr xr nw lm wm sm len step om tm bm oldRead newRead xm ss sread
    wA wD lt pd growth oβ νr ηr low high newRank oldRank wC wT oldSat newSat
    gm hm oldTruth fm old new stockRead lmLang langs bmBank td truth selected bound
    marked reg markFree nodeRead node tests

/-- The root case with the same typed read on this history. -/
theorem actual_selected_root_edge
    (Atoms : GStarAtoms V)
    {PrevT LensT WordsT SubtypesT InputsT H Moves Payload Marks Ranked Length Prev Lens Words
      Subtypes Inputs rankX δ Codes Free Largest Inside Inacc Stretch
      Rank Lang Sats Region Languages B hist n prev lens words subtypes xs
      τ νL U S g Tree v mark : V.obj}
    (tables : Rule5DcpTables V Atoms.types δ Codes Atoms.domain Atoms.arity Payload Free Largest Inside Inacc Stretch Atoms.elastic)
    (roots : ∀ u, V.mem u Atoms.root ↔ V.mem u Atoms.types ∧
      RootRealized V V.omega V.empty V.one V.two Tree νL Rank Sats Lang Atoms.arity Payload u)
    (am : V.Map Atoms.arity Atoms.types V.omega) (pm : V.Map Payload Atoms.types (V.power Codes))
    (auth : ∀ v a b, Atoms.node v a b ↔ ActualPayloadNode V Payload Marks v a b)
    (lengthMap : V.Map Length H V.omega) (prevMap : V.Map Prev H PrevT)
    (lensMap : V.Map Lens H LensT) (wordMap : V.Map Words H WordsT)
    (subtypeMap : V.Map Subtypes H SubtypesT) (inputMap : V.Map Inputs H InputsT)
    (hh : V.mem hist H)
    (ln : V.atPair Length hist n) (pv : V.atPair Prev hist prev)
    (lr : V.atPair Lens hist lens) (wr : V.atPair Words hist words)
    (sr : V.atPair Subtypes hist subtypes) (xr : V.atPair Inputs hist xs)
    (nw : V.mem n V.omega) (xm : V.Map xs n Atoms.X)
    (rise : (n = V.empty ∧ V.mem rankX τ) ∨
      (n ≠ V.empty ∧ ∃ d, V.atPair Atoms.domain prev d ∧ V.mem d τ))
    (rank : V.atPair Rank (V.succ νL) U) (sat : V.atPair Sats (V.succ νL) S)
    (gm : V.Map g V.omega U) (treeSlot : V.atPair g V.empty Tree) (nuSlot : V.atPair g V.one νL)
    (stockRead : ∀ d a b, V.mem d δ → V.mem a V.omega → V.sub b Codes → V.mem (token V d a b) Region →
      V.mem (token V d a b) Atoms.types ∧ V.atPair Atoms.domain (token V d a b) d ∧
      V.atPair Atoms.arity (token V d a b) (V.succ a) ∧ V.atPair Payload (token V d a b) b)
    (lmLang : V.Map Lang Atoms.types (V.power Codes))
    (langs : ∀ u d a, V.mem u Atoms.types → V.atPair Atoms.domain u d → V.atPair Atoms.arity u a →
      ∀ p, V.mem p (V.app Lang u) ↔ V.mem p (V.app Languages d) ∧ Rule5FreeInPrefix V Free p a)
    (bmBank : V.Map B δ (V.power Codes)) (td : V.mem τ δ)
    (truth : ∀ p, V.mem p (V.app B τ) ↔ V.mem p (V.app Languages τ) ∧ V.atPair S p g)
    (bound : ∀ b, V.sub b (V.app B τ) → V.mem (token V τ V.one b) Region)
    (available : ∀ b, (∀ p, V.mem p b ↔ V.mem p (V.app B τ) ∧ Rule5FreeInPrefix V Free p V.two) →
      V.mem (V.ordered V.empty (V.ordered V.empty (token V τ V.one b))) Moves ∧
      ∃ pkt w x, V.atPair Ranked hist pkt ∧
        RoundFields V pkt n V.empty V.empty V.empty (token V τ V.one b) w x V.empty)
    (marked : V.atPair Marks (V.ordered V.empty V.empty) mark)
    (reg : V.mem mark (V.app Languages τ)) (markFree : Rule5FreeInPrefix V Free mark V.two)
    (nodeRead : V.atPair S mark g ↔ V.mem (V.ordered v (V.ordered V.empty V.empty)) Tree)
    (node : V.mem (V.ordered v (V.ordered V.empty V.empty)) Tree)
    (tests : Rule5Tests V Free V.one (V.app Languages τ) S g Largest Inside Inacc Stretch) :
    ∃ A, V.Rel H Moves A (CodedHistoryII V V.omega V.empty Atoms.X Atoms.types Atoms.arity
      Atoms.domain Atoms.elastic Atoms.root Atoms.exceeds Payload Marks Ranked
      Length Prev Lens Words Subtypes Inputs rankX) ∧
      OriginalIIRowRead V Atoms hist Moves A Ranked Length rankX (V.app Prev hist)
        (V.app Lens hist) (V.app Words hist) (V.app Subtypes hist) (V.app Inputs hist) ∧
      ∃ u, u = token V τ V.one (V.app Payload u) ∧ V.mem u Atoms.root ∧ V.mem u Atoms.elastic ∧
        V.atPair A hist (IITriple V V.empty V.empty u) := by
  obtain ⟨A,phase,row⟩ := actual_original_phase_A Atoms (Moves := Moves)
    (Ranked := Ranked) (rankX := rankX) pm auth lengthMap prevMap lensMap wordMap subtypeMap inputMap
  refine ⟨A,phase,row _ hh,?_⟩
  exact selected_root_edge tables roots phase am pm hh ln pv lr wr sr xr nw xm rise rank sat
    gm treeSlot nuSlot stockRead lmLang langs bmBank td truth bound available marked reg markFree
    nodeRead node tests

end IU13B1.RankClock.Rule5
