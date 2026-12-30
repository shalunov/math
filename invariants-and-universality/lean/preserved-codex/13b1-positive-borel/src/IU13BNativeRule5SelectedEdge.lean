import IU13BNativeRule5SelectedBank

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000

open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- Decode the exact full-arity cut of B τ using the stock fixed
before play. The four registered tests are explicit inputs. -/
theorem selected_bank_edge
    {H Moves X Tokens Arity Domain Elastic Roots Payload Marks Ranked Length Prev Lens Words
      Subtypes Inputs rankX δ Codes Free Largest Inside Inacc Stretch
      Ranks Top Rank Lang Sats Cells Pairs Real E A
      Region Languages B hist pkt n l k t u w x s prev lens words subtypes xs i branch WordStock
      κ τ prevD β Low High C₀ T₀ S₀ S₁ g h Tree f Γ v mark : V.obj}
    (tables : Rule5DcpTables V Tokens δ Codes Domain Arity Payload Free Largest Inside Inacc Stretch Elastic)
    (cells : V.Product V.omega Top Cells) (pairs : V.Product Ranks (V.power Cells) Pairs)
    (real : V.Rel Tokens Pairs Real (NativeRule6RankRealized V V.omega Rank Arity Lang Payload Sats))
    (ext : V.Rel Tokens Tokens E (NativeActualRankExceeds V Arity Domain Rank Real))
    (phase : V.Rel H Moves A (CodedHistoryII V V.omega V.empty X Tokens Arity Domain Elastic
      Roots E Payload Marks Ranked Length Prev Lens Words Subtypes Inputs rankX))
    (am : V.Map Arity Tokens V.omega) (pm : V.Map Payload Tokens (V.power Codes))
    (hh : V.mem hist H) (stock : V.mem (V.ordered l (V.ordered t u)) Moves)
    (rp : V.atPair Ranked hist pkt) (frame : RoundFields V pkt n l k t u w x s)
    (ln : V.atPair Length hist n) (pv : V.atPair Prev hist prev)
    (lr : V.atPair Lens hist lens) (wr : V.atPair Words hist words)
    (sr : V.atPair Subtypes hist subtypes) (xr : V.atPair Inputs hist xs)
    (nw : V.mem n V.omega) (lm : V.Map lens n V.omega)
    (wm : V.Map words n WordStock) (sm : V.Map subtypes n Tokens)
    (len : V.atPair lens l i) (step : k = V.succ i)
    (om : V.Map (V.app words l) i V.omega) (tm : V.Map t k V.omega)
    (bm : V.Map branch V.omega V.omega)
    (oldRead : V.sub (V.app words l) branch) (newRead : V.sub t branch)
    (xm : V.Map xs n X) (ss : V.Map s k X) (sread : V.sub s xs)
    (wA : V.atPair Arity (V.app subtypes l) (V.succ (V.succ i)))
    (wD : V.atPair Domain (V.app subtypes l) κ)
    (lt : V.mem κ τ) (pd : V.atPair Domain prev prevD) (growth : V.mem prevD τ)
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
      V.mem (token V d a b) Tokens ∧ V.atPair Domain (token V d a b) d ∧
      V.atPair Arity (token V d a b) (V.succ a) ∧ V.atPair Payload (token V d a b) b)
    (lmLang : V.Map Lang Tokens (V.power Codes))
    (langs : ∀ u d a, V.mem u Tokens → V.atPair Domain u d → V.atPair Arity u a →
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
    V.atPair A hist (V.ordered l (V.ordered t u)) := by
  have kw : V.mem k V.omega := step.symm ▸ V.laws.infinity.1.2 _ (pair_domain lm len).2
  obtain ⟨u',ut,ud,ua,uc,ue,cut,newTruth,lift⟩ :=
    selected_bank_token stockRead pm lmLang langs bmBank td (V.laws.infinity.1.2 _ kw) truth bound
  have eq := (selected _ cut).trans ue.symm
  subst u'
  obtain ⟨hp,hb,hi,hs⟩ := tests
  have registered := (langs _ _ _ ut ud ua mark).mpr ⟨reg,markFree⟩
  exact same_history_edge tables cells pairs real ext phase am pm hh stock rp frame ln pv lr wr sr xr
    nw lm wm sm len step om tm bm oldRead newRead xm ss sread ut ua wA ud wD lt pd growth
    oβ νr ηr low high newRank oldRank wC wT oldSat uc newSat gm hm oldTruth newTruth
    fm old new marked registered nodeRead node ⟨lift _ hp,lift _ hb,lift _ hi,lift _ hs⟩

end IU13B1.RankClock.Rule5
