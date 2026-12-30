import IU13BNativeRule5CodedPhase
import IU13BNativeRule6Assignments
import IU13BNativeScopedAssignmentBounds

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000

open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- Fix dcp, ranked realization, Exceeds and legal edges before any
history or token is selected. The payload map is shared throughout. -/
theorem original_move_tables
    {H Moves X Tokens Arity Domain Roots Payload Marks Ranked Length Prev Lens Words
      Subtypes Inputs rankX δ Codes Free Largest Inside Inacc Stretch
      Ranks Top Rank Lang Sats : V.obj}
    (dm : V.Map Domain Tokens δ) (am : V.Map Arity Tokens V.omega)
    (pm : V.Map Payload Tokens (V.power Codes))
    (su : ∀ u, V.mem u Tokens → ∃ q, V.mem q V.omega ∧ V.atPair Arity u (V.succ q)) :
    ∃ Elastic Cells Pairs Real E A,
      Rule5DcpTables V Tokens δ Codes Domain Arity Payload Free Largest Inside Inacc Stretch Elastic ∧
      V.Product V.omega Top Cells ∧ V.Product Ranks (V.power Cells) Pairs ∧
      V.Rel Tokens Pairs Real (NativeRule6RankRealized V V.omega Rank Arity Lang Payload Sats) ∧
      V.Rel Tokens Tokens E (NativeActualRankExceeds V Arity Domain Rank Real) ∧
      V.Rel H Moves A (CodedHistoryII V V.omega V.empty X Tokens Arity Domain Elastic Roots E
        Payload Marks Ranked Length Prev Lens Words Subtypes Inputs rankX) := by
  obtain ⟨Elastic,et⟩ := rule5_dcp_tables (Free := Free) (Largest := Largest)
    (Inside := Inside) (Inacc := Inacc) (Stretch := Stretch) dm am pm su
  obtain ⟨Cells,Pairs,Real,E,c,p,r,e⟩ :=
    native_rule6_rank_tables V Tokens Ranks Top Rank Arity Domain Lang Payload Sats
  obtain ⟨A,a⟩ := original_phase_table V H Moves X Tokens Arity Domain Elastic Roots E
    Payload Marks Ranked Length Prev Lens Words Subtypes Inputs rankX
  exact ⟨Elastic,Cells,Pairs,Real,E,A,et,c,p,r,e,a⟩

private theorem same_branch_pred
    {i k t old branch : V.obj}
    (iw : V.mem i V.omega) (step : k = V.succ i)
    (om : V.Map old i V.omega) (tm : V.Map t k V.omega)
    (bm : V.Map branch V.omega V.omega)
    (oldRead : V.sub old branch) (newRead : V.sub t branch) :
    CodedGStarPred V V.omega k i t old := by
  refine ⟨iw,step,om,?_⟩
  intro j a ji ja
  have jk : V.mem j k := step.symm ▸ (V.mem_succ _ _).mpr (.inl ji)
  have eq := (map_at bm (newRead _ (tm.2 _ jk).2)).symm.trans (map_at bm (oldRead _ ja))
  exact eq ▸ (tm.2 _ jk).2

/-- The earlier subtype is read at l, while strict domain growth is
checked against the immediately preceding II move. The new tuple,
node mark and all four dcp tests use exactly S₁ and h. -/
theorem same_history_edge
    {H Moves X Tokens Arity Domain Elastic Roots Payload Marks Ranked Length Prev Lens Words
      Subtypes Inputs rankX δ Codes Free Largest Inside Inacc Stretch
      Ranks Top Rank Lang Sats Cells Pairs Real E A
      hist pkt n l k t u w x s prev lens words subtypes xs i branch WordStock
      κ τ prevD β Low High C₀ C₁ T₀ S₀ S₁ g h Tree f Γ v mark : V.obj}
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
    (uu : V.mem u Tokens) (uA : V.atPair Arity u (V.succ (V.succ k)))
    (wA : V.atPair Arity (V.app subtypes l) (V.succ (V.succ i)))
    (uD : V.atPair Domain u τ) (wD : V.atPair Domain (V.app subtypes l) κ)
    (lt : V.mem κ τ) (pd : V.atPair Domain prev prevD) (growth : V.mem prevD τ)
    (oβ : V.Ordinal β) (νr : V.mem (V.succ β) Ranks)
    (ηr : V.mem (V.succ (V.succ (V.succ β))) Ranks)
    (low : V.sub Low Top) (high : V.sub High Top)
    (newRank : V.atPair Rank (V.succ β) Low)
    (oldRank : V.atPair Rank (V.succ (V.succ (V.succ β))) High)
    (wC : V.atPair Lang (V.app subtypes l) C₀) (wT : V.atPair Payload (V.app subtypes l) T₀)
    (oldSat : V.atPair Sats (V.succ (V.succ (V.succ β))) S₀)
    (uC : V.atPair Lang u C₁)
    (newSat : V.atPair Sats (V.succ β) S₁)
    (gm : V.Map g V.omega High) (hm : V.Map h V.omega Low)
    (oldTruth : ∀ c, V.mem c T₀ ↔ V.mem c C₀ ∧ V.atPair S₀ c g)
    (newTruth : ∀ c, V.mem c (V.app Payload u) ↔ V.mem c C₁ ∧ V.atPair S₁ c h)
    (fm : V.Map f k Γ) (old : NativeRule6Tuple V Tree f i β g)
    (new : NativeRule6Tuple V Tree f k β h)
    (marked : V.atPair Marks (V.ordered s t) mark) (reg : V.mem mark C₁)
    (nodeRead : V.atPair S₁ mark h ↔ V.mem (V.ordered v (V.ordered k t)) Tree)
    (node : V.mem (V.ordered v (V.ordered k t)) Tree)
    (tests : Rule5Tests V Free (V.succ k) C₁ S₁ h Largest Inside Inacc Stretch) :
    V.atPair A hist (V.ordered l (V.ordered t u)) := by
  obtain ⟨ll,iw⟩ := pair_domain lm len
  have kw : V.mem k V.omega := step.symm ▸ V.laws.infinity.1.2 _ iw
  have el := (rule5_selected_elastic_iff tables am uu (V.laws.infinity.1.2 _ kw)
    uA newTruth).mpr tests
  have up := (pm.2 _ uu).2
  have ex := native_rule6_claim65_exceeds cells pairs real ext lm sm len step uu uA wA
    uD wD lt oβ νr ηr low high newRank oldRank wC wT oldSat uC up newSat gm hm
    oldTruth newTruth fm old new
  have pr := same_branch_pred iw step om tm bm oldRead newRead
  have ne : n ≠ V.empty := nonempty_set ll
  have nk : k ≠ V.empty := step.symm ▸ V.succ_ne i
  apply (phase.2 _ _ hh stock).mpr
  refine ⟨pkt,n,l,k,t,u,w,x,s,_,prev,lens,words,subtypes,xs,rp,frame,
    ln,pv,lr,wr,sr,xr,rfl,rfl,nw,kw,tm,uu,uA,el,xm,ss,?_,
    ⟨_,_,mark,up,rfl,marked,(newTruth _).mpr ⟨reg,nodeRead.mpr node⟩⟩,
    ⟨τ,uD,.inr ⟨ne,prevD,pd,growth⟩⟩,
    .inr ⟨nk,ll,i,_,_,len,(wm.2 _ ll).2,(sm.2 _ ll).2,pr,ex⟩⟩
  intro j jk
  exact ⟨(pair_domain xm (sread _ (ss.2 _ jk).2)).1,fun _ a => sread _ a⟩

end IU13B1.RankClock.Rule5
