import IU13BNativeRule5TypedEdge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000

open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- Construct the exact new token. The candidate stock and the ranked
history have to admit this packet. No choice of u, elastic membership,
Exceeds edge or legal edge is supplied. The four genuine registered
truth tests and the mark interpretation remain explicit inputs. -/
theorem choose_nonroot_move
    (Atoms : GStarAtoms V)
    {PrevT LensT WordsT SubtypesT InputsT H Moves Payload Marks Ranked Length Prev Lens Words
      Subtypes Inputs rankX δ Codes Free Largest Inside Inacc Stretch
      Ranks Top Rank Lang Sats Cells Pairs Real
      Region Languages B hist n l k t s prev lens words subtypes xs i branch WordStock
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
    (hh : V.mem hist H)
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
    (available : ∀ b, (∀ p, V.mem p b ↔ V.mem p (V.app B τ) ∧
      Rule5FreeInPrefix V Free p (V.succ (V.succ k))) →
      V.mem (IITriple V l t (token V τ (V.succ k) b)) Moves ∧
      ∃ pkt w x, V.atPair Ranked hist pkt ∧
        RoundFields V pkt n l k t (token V τ (V.succ k) b) w x s)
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
      ∃ u, u = token V τ (V.succ k) (V.app Payload u) ∧ V.mem u Atoms.elastic ∧
        V.atPair Atoms.exceeds u (V.app subtypes l) ∧ V.atPair A hist (IITriple V l t u) := by
  have kw : V.mem k V.omega := step.symm ▸ V.laws.infinity.1.2 _ (pair_domain lm len).2
  have qw := V.laws.infinity.1.2 _ kw
  obtain ⟨u,ut,ud,ua,uc,ue,cut,newTruth,lift⟩ :=
    selected_bank_token stockRead pm lmLang langs bmBank td qw truth bound
  obtain ⟨stock,pkt,w,x,rp,frame⟩ := available _ cut
  rw [← ue] at stock frame
  obtain ⟨hp,hb,hi,hs⟩ := tests
  have selectedTests : Rule5Tests V Free (V.succ k) (V.app Lang u) S₁ h Largest Inside Inacc Stretch :=
    ⟨lift _ hp,lift _ hb,lift _ hi,lift _ hs⟩
  have elastic := (rule5_selected_elastic_iff tables am ut qw ua newTruth).mpr selectedTests
  have ex := native_rule6_claim65_exceeds cells pairs real ext lm sm len step ut ua wA ud wD lt
    oβ νr ηr low high newRank oldRank wC wT oldSat uc (pm.2 _ ut).2 newSat gm hm oldTruth
    newTruth fm old new
  have registered := (langs _ _ _ ut ud ua mark).mpr ⟨reg,markFree⟩
  obtain ⟨A,phase,row⟩ := actual_original_phase_A Atoms (Moves := Moves)
    (Ranked := Ranked) (rankX := rankX) pm auth lengthMap prevMap lensMap wordMap subtypeMap inputMap
  refine ⟨A,phase,row _ hh,u,ue,elastic,ex,?_⟩
  exact same_history_edge tables cells pairs real ext phase am pm hh stock rp frame ln pv lr wr sr xr
    nw lm wm sm len step om tm bm oldRead newRead xm ss sread ut ua wA ud wD lt pd growth
    oβ νr ηr low high newRank oldRank wC wT oldSat uc newSat gm hm oldTruth newTruth
    fm old new marked registered nodeRead node selectedTests

end IU13B1.RankClock.Rule5
