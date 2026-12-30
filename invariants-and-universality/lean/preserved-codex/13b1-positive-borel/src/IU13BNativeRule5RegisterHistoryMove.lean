import IU13BNativeRule5TwoRanks
import IU13BNativeRule5RegisterHistoryRead

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 48000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.RankClock.Rule5
open HistoryMark
variable {V : ZFCModel.{0}}

/-- The upper and lower ranks, the given history, and the chosen token
are unchanged. The canonical original-node registry is supplied once
by original_node_marks. The candidate stock and ranked packet are
constructed here. Only the frame and Stretch reads remain on the
last implication. -/
theorem registered_nonroot_move
    (Atoms : GStarAtoms V)
    {PrevT LensT WordsT SubtypesT InputsT H Payload Marks Length Prev Lens Words
      Subtypes Inputs rankX δ Codes Free Largest Inside Inacc Stretch
      Ranks Top Rank Lang Sats Cells Pairs Real
      W Raw Names Pool F θ Tower SLow hist n l k t s prev lens words subtypes xs i branch WordStock
      β Low High C₀ T₀ S₀ S₁ g h Tree f Γ v Requests T Clock K c z j
      m leftBits rightBits aux win pref trace E D EL ER ML MR Mk Par Var Global
      Fl Bdy LF BF Atomic Left Right Q Body : V.obj}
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
    (prevOK : V.mem prev Atoms.types)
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
    (stockRead : ∀ d a b, V.mem d δ → V.mem a V.omega → V.sub b Codes → V.mem (token V d a b) (V.app W δ) →
      V.mem (token V d a b) Atoms.types ∧ V.atPair Atoms.domain (token V d a b) d ∧
      V.atPair Atoms.arity (token V d a b) (V.succ a) ∧ V.atPair Payload (token V d a b) b)
    (lmLang : V.Map Lang Atoms.types (V.power Codes))
    (langs : ∀ u d a, V.mem u Atoms.types → V.atPair Atoms.domain u d → V.atPair Atoms.arity u a →
      ∀ p, V.mem p (V.app Lang u) ↔ (V.mem p Codes ∧ ordinaryFrozenLanguagePair V (V.app W d) d p) ∧ Rule5FreeInPrefix V Free p a)
    (wood : Woodin V δ) (lev : levels V δ W)
    (oθ : V.Ordinal θ) (tower : levels V θ Tower)
    (scope : V.mem (V.succ β) (V.succ θ)) (db : V.mem δ β)
    (upper : Low = V.app Tower (V.succ β))
    (rankRead : V.atPair Rank β (V.app Tower β)) (lowSat : V.atPair Sats β SLow)
    (treeLower : V.mem Tree (V.app Tower β))
    (pairsLower : ∀ j, V.mem j k → V.mem (V.ordered j (V.app f j)) (V.app Tower β))
    (rawδ : V.mem Raw (V.app W δ)) (prod : V.Product Raw Names Codes)
    (names : ∀ m, V.mem m Names → ∃ D, V.sub D V.omega ∧ V.Map m D Pool)
    (dm : V.Map Atoms.domain Atoms.types δ) (xd : V.mem rankX δ)
    (freeLift : ∀ c m, V.mem c Raw → V.mem m Names → ∀ i,
      V.atPair Free (V.ordered c m) i ↔ V.mem i V.omega ∧ V.atPair F c i)
    (inputAlphabet : Atoms.X = V.two)
    (vd : V.mem v (V.app W δ)) (pool : V.sub (V.app W δ) Pool)
    (dict : ∀ z a, V.mem z V.omega → V.mem a Pool → V.mem (HistoryMark.names V z a) Names)
    (req : ∀ s t k, V.mem k V.omega → V.Map s k V.two → V.Map t k V.omega →
      V.mem (V.ordered s t) Requests)
    (reg : V.Rel Requests Codes Marks (MarkAt V V.omega V.two V.one T Clock c z))
    (clk : GStarBinaryClock V Clock) (mw : V.mem m V.omega)
    (clockAt : k = V.app Clock m) (eq : v = PackNode V m leftBits rightBits aux win pref trace)
    (vt : V.mem v T) (tk : V.atPair K v (V.app Clock m))
    (padded : ∀ pref, V.mem pref Tree ↔ VacuousNode V T K pref)
    (bits : ∀ i, V.mem i m →
      (V.app xs (V.app Clock i) = V.one ↔ V.mem i leftBits) ∧
      (V.app xs (V.succ (V.app Clock i)) = V.one ↔ V.mem i rightBits))
    (env : ∀ h, V.mem h E ↔ V.Map h V.omega Low)
    (nodes : V.Product Codes E D)
    (leftEdges : V.Rel Codes Codes LF (frozenPacketEdge V Fl))
    (bodyEdges : V.Rel Codes Codes BF (frozenPacketEdge V Bdy))
    (atomic : ∀ pref, V.mem pref Atomic ↔ V.mem pref D ∧ ∃ c name trace,
        pref = V.ordered (V.ordered c name) trace ∧
        globalFrozenAtomic V EL ER ML MR Mk Par Var Global name c trace)
    (left : V.Rel D D Left (fun pref q => ∃ c c' e,
        pref = V.ordered c e ∧ q = V.ordered c' e ∧ V.atPair LF c c'))
    (quant : ∀ pref, V.mem pref Q ↔ V.mem pref D ∧
      (∃ c trace aux, pref = V.ordered c trace ∧ V.atPair BF c aux))
    (truth : ∀ pref, V.mem pref S₁ ↔ V.mem pref D ∧ sharpTruthStep V Atomic Left Right Q Body S₁ pref)
    (cr : V.mem c Raw) (zw : V.mem z V.omega)
    (free : ∀ i, V.atPair F c i → i = V.empty)
    (noLeft : ∀ i, ¬ V.atPair Fl c i) (noBody : ∀ i, ¬ V.atPair Bdy c i)
    (noEq : ∀ i, ¬ V.atPair EL c i) (noMk : ∀ i, ¬ V.atPair Mk c i)
    (ml : ∀ i, V.atPair ML c i ↔ i = z) (mr : ∀ i, V.atPair MR c i ↔ i = j)
    (reserved : ∀ i, ¬ V.atPair Var z i) (slot : ∀ i, V.atPair Var j i ↔ i = V.empty)
    (fresh : ∀ x, ¬ V.atPair Global z x) (clean : ∀ x, ¬ V.atPair Global j x) :
    ∃ Moves Packets Ranked mark, HistoryMoves V Atoms.types Moves ∧
      HistoryPackets V Atoms.types Atoms.X Packets ∧
      V.Rel H Packets Ranked (HistoryPacketAt V Length Inputs Atoms.X) ∧
      V.atPair Marks (V.ordered s t) mark ∧
      Rule5FreeInPrefix V Free mark (V.succ (V.succ k)) ∧
      (V.atPair S₁ mark h ↔ V.mem (V.ordered v (V.ordered k t)) Tree) ∧
      V.mem (V.ordered v (V.ordered k t)) Tree ∧
    ∃ A, V.Rel H Moves A (CodedHistoryII V V.omega V.empty Atoms.X Atoms.types Atoms.arity
      Atoms.domain Atoms.elastic Atoms.root Atoms.exceeds Payload Marks Ranked
      Length Prev Lens Words Subtypes Inputs rankX) ∧
      OriginalIIRowRead V Atoms hist Moves A Ranked Length rankX (V.app Prev hist)
        (V.app Lens hist) (V.app Words hist) (V.app Subtypes hist) (V.app Inputs hist) ∧
    RankInaccessibleAt V Low δ ∧
    (∀ r, sharpClassSat V.mem (fun y => V.mem y Low) r nativeLargestFormula) ∧
    (∀ i, V.mem i (V.succ k) → ∃ y, V.mem y Low ∧ V.mem (V.app h i) y) ∧
    ∃ a L B R P Lq Bq Lower Truth Cut Signed,
      V.atPair Rank β (V.app Tower β) ∧ V.atPair Sats β SLow ∧
      NativePaddedDcpPrefix V (V.app Tower β) V.omega V.empty (V.succ k) h a ∧
      (∀ i, V.mem i (V.succ k) → V.app a i = V.app h i) ∧
      V.Map L δ (V.power Codes) ∧ V.Map B δ (V.power Codes) ∧
      (∀ i, V.mem i δ → ∀ p, V.mem p (V.app L i) ↔
        V.mem p Codes ∧ ordinaryFrozenLanguagePair V (V.app W i) i p) ∧
      (∀ i, V.mem i δ → typeTruth V (V.app L i) S₁ h (V.app B i)) ∧
      V.sub R Raw ∧ V.Product R Names P ∧
      (∀ p, V.mem p P ↔ V.mem p Codes ∧ Rule5FreeInPrefix V Free p (V.succ k)) ∧
      V.Map Lq δ (V.power P) ∧ V.Map Bq δ (V.power P) ∧
      (∀ i, V.mem i δ →
        (∀ p, V.mem p (V.app Lq i) ↔ V.mem p (V.app L i) ∧ Rule5FreeInPrefix V Free p (V.succ k)) ∧
        (∀ p, V.mem p (V.app Bq i) ↔ V.mem p (V.app B i) ∧ Rule5FreeInPrefix V Free p (V.succ k))) ∧
      (∀ i, V.mem i δ → typeTruth V (V.app Lq i) S₁ h (V.app Bq i)) ∧
      V.Map Lower δ (V.power P) ∧
      (∀ i, V.mem i δ → typeTruth V (V.app Lq i) SLow a (V.app Lower i)) ∧
      (∀ p i, V.mem (V.ordered p i) Truth ↔
        V.mem i δ ∧ V.mem p (V.app Lq i) ∧ V.atPair SLow p a) ∧
      (∀ p, V.mem p Cut ↔ V.mem p P ∧ V.mem p (V.app W δ)) ∧
      FrozenTags V Cut Truth V.empty V.one Signed ∧ V.sub Signed (V.app W δ) ∧
      ∀ ζ, V.mem ζ δ →
        ∃ τ u, V.mem ζ τ ∧ V.mem τ δ ∧ Inaccessible V τ ∧ StrongBelow V δ Signed τ ∧
          (∀ j, V.mem j δ → ∃ α, V.mem j α ∧ V.mem α δ ∧ V.mem τ α ∧ Inaccessible V α ∧
            V.mem (V.succ (V.succ (V.succ α))) δ ∧ Strength V δ Signed τ (V.succ (V.succ (V.succ α)))) ∧
          V.mem (V.app Lower τ) (V.app W δ) ∧
          (∀ Relativize, V.Map Relativize (V.app Lq τ) (V.app Lq τ) →
            (∀ p, V.mem p (V.app Lq τ) → ∃ r, V.mem r (V.app Lq τ) ∧ V.atPair Relativize p r ∧
              (V.atPair S₁ r h ↔ V.atPair SLow p a)) →
            ∃ M, MinusCut V (V.app Lq τ) Relativize (V.app Bq τ) M ∧ M = V.app Lower τ) ∧
          V.mem u Atoms.types ∧ V.atPair Atoms.domain u τ ∧ V.atPair Atoms.arity u (V.succ (V.succ k)) ∧
          u = token V τ (V.succ k) (V.app Payload u) ∧
          (∀ p, V.mem p (V.app Payload u) ↔ V.mem p (V.app B τ) ∧ Rule5FreeInPrefix V Free p (V.succ (V.succ k))) ∧
          (∀ p, V.mem p (V.app Bq τ) ↔ V.mem p (V.app Payload u) ∧ Rule5FreeInPrefix V Free p (V.succ k)) ∧
          V.atPair Atoms.exceeds u (V.app subtypes l) ∧
          (V.mem u Atoms.elastic ↔ Rule5Tests V Free (V.succ k) (V.app Lq τ) S₁ h Largest Inside Inacc Stretch) ∧
          V.mem (IITriple V l t u) Moves ∧
            (∃ pkt w x, V.atPair Ranked hist pkt ∧ RoundFields V pkt n l k t u w x s) ∧
          V.mem mark (V.app L τ) ∧ Atoms.node u s t ∧
          (FrameReads V Free (V.succ k) (V.app Lq τ) S₁ h Largest Inside Inacc Low (V.app Tower β) δ τ →
            Rule5RegisteredTest V Free (V.succ k) (V.app Lq τ) S₁ h Stretch →
            V.atPair A hist (IITriple V l t u)) := by
  obtain ⟨Moves,Packets,Ranked,moves,packets,ranked⟩ :=
    original_history_registers V H Length Inputs Atoms.types Atoms.X
  obtain ⟨mark,ξ,marked,markFree,nodeRead,node,ξd,registration⟩ :=
    selected_history_mark wood.1 lev vd pool prod dict freeLift req reg clk mw clockAt eq vt tk
      padded tm (inputAlphabet ▸ xm) (inputAlphabet ▸ ss) sread bits hm new.1 env nodes
      leftEdges bodyEdges atomic left quant truth cr zw free noLeft noBody noEq noMk
      ml mr reserved slot fresh clean
  obtain ⟨A,phase,row,inacc,largest,inside,a,L,B,R,P,Lq,Bq,Lower,Truth,Cut,Signed,
    rankAt,satAt,cutA,priorA,ll,bb,full,upperTruth,sub,pr,pc,ls,bs,agree,
    small,lowMap,lowTruth,rows,oldcut,tags,bank,select⟩ :=
    lower_cofinal_nonroot_move Atoms (Moves := Moves) (Ranked := Ranked) tables
      cells pairs real ext am pm auth lengthMap prevMap lensMap wordMap subtypeMap inputMap
      hh ln pv lr wr sr xr nw lm wm sm len step om tm bm oldRead newRead xm ss sread wA
      prevOK oβ νr ηr low high newRank oldRank wC wT oldSat newSat gm hm oldTruth fm old new
      stockRead lmLang langs wood lev oθ tower scope db upper rankRead lowSat treeLower pairsLower
      rawδ prod names dm xd freeLift marked markFree nodeRead node
  refine ⟨Moves,Packets,Ranked,mark,moves,packets,ranked,marked,markFree,nodeRead,node,
    A,phase,row,inacc,largest,inside,a,L,B,R,P,Lq,Bq,Lower,Truth,Cut,Signed,rankAt,satAt,
    cutA,priorA,ll,bb,full,upperTruth,sub,pr,pc,ls,bs,agree,small,lowMap,lowTruth,
    rows,oldcut,tags,bank,?_⟩
  intro ζ zd
  have od := wood.1.1.1
  have both : ∃ γ, V.mem γ δ ∧ ∀ τ, V.mem τ δ → V.mem γ τ → V.mem ζ τ ∧ V.mem ξ τ := by
    rcases od.2.2 _ _ zd ξd with e|lt|gt
    · subst ξ
      exact ⟨ζ,zd,fun _ _ zt => ⟨zt,zt⟩⟩
    · exact ⟨ξ,ξd,fun _ td xt => ⟨(ord_mem od td).1 _ xt _ lt,xt⟩⟩
    · exact ⟨ζ,zd,fun _ td zt => ⟨zt,(ord_mem od td).1 _ zt _ gt⟩⟩
  obtain ⟨γ,gd,dominates⟩ := both
  obtain ⟨τ,u,gt,td,ht,strong,supports,lowerδ,minus,ut,ud,ua,ue,cut,short,ex,elastic,edge⟩ :=
    select γ gd
  obtain ⟨zt,xt⟩ := dominates τ td gt
  obtain ⟨stock,packetAt⟩ :=
    nonroot_register_read moves packets ranked hh ln xr nw lm len step tm xm ss sread ut
  have mc := registration τ xt td _ (full τ td)
  have member := selected_payload_mark marked markFree nodeRead node mc (upperTruth τ td) cut
  exact ⟨τ,u,zt,td,ht,strong,supports,lowerδ,minus,ut,ud,ua,ue,cut,short,ex,elastic,
    stock,packetAt,mc,(auth _ _ _).mpr member,edge stock packetAt mc⟩

end IU13B1.RankClock.Rule5
