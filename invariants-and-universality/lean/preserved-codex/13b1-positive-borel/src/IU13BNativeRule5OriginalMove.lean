import IU13BNativeRule5DcpMinus
import IU13BNativeRule5UniformTruth
import IU13BNativeRule5LanguageCutoff
import IU13BNativeRule5FiniteMark
import IU13BNativeRule5ParseNames
import IU13BNativeRule5DeriveMoving
import IU13BNativeRule5RegisterHistoryMove

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 70000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.RankClock.Rule5
open HistoryMark
variable {V : ZFCModel.{0}}

/-- Same selected history. The original upper payload, all four
registered tests, the lower projected type, the node and the legal
edge refer to the same selected token. -/
theorem original_legal_nonroot_move
    (Atoms : GStarAtoms V)
    {PrevT LensT WordsT SubtypesT InputsT H Payload Marks Length Prev Lens Words
      Subtypes Inputs rankX δ Codes Free Largest Inside Inacc Stretch
      Ranks Top Rank Lang Sats Cells Pairs Real
      W Raw Names Pool EncName F θ Tower SLow hist n l k t s prev lens words subtypes xs i branch WordStock
      β Low High C₀ T₀ S₀ S₁ g h Tree f Γ v T Clock K
      m leftBits rightBits aux win pref trace EL ER ML MR Mk Par Var Global
      Fl Fr Bdy PP namedδ : V.obj}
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
    (prod : V.Product Raw Names Codes)
    (finite : Scope.FiniteNames V EncName Pool Names)
    (dm : V.Map Atoms.domain Atoms.types δ) (xd : V.mem rankX δ)
    (freeLift : ∀ c m, V.mem c Raw → V.mem m Names → ∀ i,
      V.atPair Free (V.ordered c m) i ↔ V.mem i V.omega ∧ V.atPair F c i)
    (inputAlphabet : Atoms.X = V.two)
    (vd : V.mem v (V.app W δ)) (pool : V.sub (V.app W δ) Pool)
    (clk : GStarBinaryClock V Clock) (mw : V.mem m V.omega)
    (clockAt : k = V.app Clock m) (eq : v = PackNode V m leftBits rightBits aux win pref trace)
    (vt : V.mem v T) (tk : V.atPair K v (V.app Clock m))
    (padded : ∀ pref, V.mem pref Tree ↔ VacuousNode V T K pref)
    (bits : ∀ i, V.mem i m →
      (V.app xs (V.app Clock i) = V.one ↔ V.mem i leftBits) ∧
      (V.app xs (V.succ (V.app Clock i)) = V.one ↔ V.mem i rightBits))
    (sy : Frame.Syntax V PP Raw) (rf : Scope.RawFree V Raw Var F)
    (book : Scope.AddressBook V EncName Var namedδ)
    (gl : ∀ j x, V.atPair Global j x ↔ j = namedδ ∧ x = δ)
    (parδ : V.mem Par (V.app W δ)) (varδ : V.mem Var (V.app W δ))
    (encδ : V.mem EncName (V.app W δ))
    (dec : Scope.RawDecoders V Raw EL ER ML MR Mk Fl Fr Bdy)
    {β₀ SAnchor : V.obj}
    (anchorBound : V.mem (V.succ β₀) (V.succ θ)) (anchorAbove : V.mem δ β₀)
    (anchor : V.atPair Sats (V.succ β₀) SAnchor)
    (frozen : ∀ ν S, V.mem ν (V.succ θ) → V.mem δ ν → V.atPair Sats ν S →
      Scope.FrozenGlobal V (V.app Tower ν) Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S)
    (nodeReg : Scope.NodeRegistration V T Clock Codes Marks Raw F EL ER ML MR Mk Var Global Fl Bdy EncName)
    (regTests : Scope.Registries V δ W (V.app Tower (V.succ β₀)) (V.app Tower β₀) PP Par Var EncName
      namedδ Codes Free SAnchor Largest Inside Inacc Stretch) :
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
          (∀ j, V.mem j δ → ∃ α E₀, V.mem j α ∧ V.mem α δ ∧ V.mem τ α ∧ Inaccessible V α ∧
            V.mem (derivedCutoff V α) δ ∧ Strength V δ Signed τ (derivedCutoff V α) ∧
            DerivedLowerAt V Low δ W θ τ j α Signed Lq Lower E₀) ∧
          V.mem (V.app Lower τ) (V.app W δ) ∧
          Scope.SelectedDcpMinus V δ Atoms.types Codes Raw Names F Low (V.app Tower β)
            S₁ SLow Largest Inside u τ (V.succ k) (V.app Lq τ) (V.app Bq τ) (V.app Lower τ) ∧
          (∀ j, V.mem j δ → ∃ α E₀, V.mem j α ∧ V.mem α δ ∧ V.mem τ α ∧ Inaccessible V α ∧
            DerivedLowerAt V Low δ W θ τ j α Signed Lq Lower E₀ ∧
            ScopedCanonicalPackedStrengthNames V Low (V.app Tower β) V.omega Par Var β
              j a τ α E₀ (V.power PP) (Frame.child V) (Frame.masks V) EncName namedδ δ) ∧
          V.mem u Atoms.types ∧ V.atPair Atoms.domain u τ ∧ V.atPair Atoms.arity u (V.succ (V.succ k)) ∧
          u = token V τ (V.succ k) (V.app Payload u) ∧
          (∀ p, V.mem p (V.app Payload u) ↔ V.mem p (V.app B τ) ∧ Rule5FreeInPrefix V Free p (V.succ (V.succ k))) ∧
          (∀ p, V.mem p (V.app Bq τ) ↔ V.mem p (V.app Payload u) ∧ Rule5FreeInPrefix V Free p (V.succ k)) ∧
          V.atPair Atoms.exceeds u (V.app subtypes l) ∧
          (V.mem u Atoms.elastic ↔ Rule5Tests V Free (V.succ k) (V.app Lq τ) S₁ h Largest Inside Inacc Stretch) ∧
          V.mem (IITriple V l t u) Moves ∧
            (∃ pkt w x, V.atPair Ranked hist pkt ∧ RoundFields V pkt n l k t u w x s) ∧
          V.mem mark (V.app L τ) ∧ Atoms.node u s t ∧
          Scope.OriginalStretch V Low Par Var (V.app W V.omega) (V.succ k) τ (V.power PP)
            (Frame.child V) (Frame.masks V) EncName namedδ δ h ∧
          Scope.RankedTests V W τ (V.succ k) (V.app Lq τ) (V.app Bq τ) (V.app Payload u) S₁ h
            Largest Inside Inacc Stretch ∧
          V.mem u Atoms.elastic ∧ V.atPair A hist (IITriple V l t u) := by
  obtain ⟨Requests,c,z,j,zi,slotPos,slotAddr,req,reg,cr,free,noLeft,noBody,
    noEq,noMk,ml,mr,reserved,slot,fresh,clean⟩ := nodeReg
  have lo := frozen β SLow (below_top (below_le oθ scope (at_top _ _))) db lowSat
  have upperEval := frozen _ _ scope (below_top db) newSat
  rw [← upper] at upperEval
  obtain ⟨LF,RF,BF,E,D,Atomic,Left,Right,Q,Body,leftEdges,_,bodyEdges,env,nodes,
    atomic,left,_,quant,_,_,truth⟩ := upperEval
  have en := book.enc
  have rawδ := Scope.parse_raw_rank wood.1 lev sy
  have names := finite.bound en
  have dict := fun a (ap : V.mem a Pool) => finite.singleton slotPos slotAddr ap
  obtain ⟨Moves,Packets,Ranked,moves,packets,ranked⟩ :=
    original_history_registers V H Length Inputs Atoms.types Atoms.X
  obtain ⟨mark,ξ,marked,markFree,nodeRead,node,ξd,registration⟩ :=
    selected_finite_mark wood.1 lev vd pool prod dict freeLift req reg clk mw clockAt eq vt tk
      padded tm (inputAlphabet ▸ xm) (inputAlphabet ▸ ss) sread bits hm new.1 env nodes
      leftEdges bodyEdges atomic left quant truth cr free noLeft noBody noEq noMk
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
  intro ζ₀ z₀d
  obtain ⟨ζ,zd,cutoff⟩ := compiler_cutoff wood.1 lev z₀d parδ varδ encδ
  have od := wood.1.1.1
  have both : ∃ γ, V.mem γ δ ∧ ∀ τ, V.mem τ δ → V.mem γ τ → V.mem ζ τ ∧ V.mem ξ τ := by
    rcases od.2.2 _ _ zd ξd with e|lt|gt
    · subst ξ
      exact ⟨ζ,zd,fun _ _ zt => ⟨zt,zt⟩⟩
    · exact ⟨ξ,ξd,fun _ td xt => ⟨(ord_mem od td).1 _ xt _ lt,xt⟩⟩
    · exact ⟨ζ,zd,fun _ td zt => ⟨zt,(ord_mem od td).1 _ zt _ gt⟩⟩
  obtain ⟨γ,gd,dominates⟩ := both
  obtain ⟨b,bd,rsub⟩ := (lev.2 _ (at_top _ _) _).mp rawδ
  obtain ⟨r₀,rd₀,gr,br⟩ := IU13B1.Dom.above_both wood.1 gd bd
  obtain ⟨τ,u,rt,td,ht,strong,supports,lowerδ,minus,ut,ud,ua,ue,cut,short,ex,elastic,edge⟩ :=
    select r₀ rd₀
  have rawLow : V.sub Raw (V.app W τ) := fun _ rr =>
    lev.mono od (below_top td) ((ord_mem od td).1 _ rt _ br) _ (rsub _ rr)
  obtain ⟨zt,xt⟩ := dominates τ td ((ord_mem od td).1 _ rt _ gr)
  obtain ⟨stock,packetAt⟩ :=
    nonroot_register_read moves packets ranked hh ln xr nw lm len step tm xm ss sread ut
  have mc := registration τ xt td _ (full τ td)
  have member := selected_payload_mark marked markFree nodeRead node mc (upperTruth τ td) cut
  obtain ⟨z₀t,part,vart,enct⟩ := cutoff _ td zt
  have derived : ∀ j, V.mem j δ → ∃ α E₀, V.mem j α ∧ V.mem α δ ∧ V.mem τ α ∧ Inaccessible V α ∧
      V.mem (derivedCutoff V α) δ ∧ Strength V δ Signed τ (derivedCutoff V α) ∧
      DerivedLowerAt V Low δ W θ τ j α Signed Lq Lower E₀ := by
    intro i₀ iδ
    obtain ⟨α,ia,ad,ta,ha,cd,st⟩ := supports i₀ iδ
    obtain ⟨E₀,test⟩ := derive_moving_lower wood.1 lev oθ tower scope db upper td rawLow sub pr
      names full pc (fun _ h0 => (agree _ h0).1) lowTruth rows tags ia ad ta ha cd st
    exact ⟨α,E₀,ia,ad,ta,ha,cd,st,test⟩
  have kw : V.mem k V.omega := step.symm ▸ V.laws.infinity.1.2 _ (pair_domain lm len).2
  have qw := V.laws.infinity.1.2 _ kw
  obtain ⟨stretch,frame,tests,rankedTests⟩ :=
    Scope.uniform_selected_tests wood.1 lev oθ tower scope db ht sy finite book pool prod
      freeLift full (fun _ id => (agree _ id).1) qw cutA lowTruth gl dec lo rf hm
      derived upper td part vart enct anchorBound anchorAbove anchor
      (fun _ _ sc ds => frozen _ _ sc (below_top ds)) regTests newSat (small τ td) short largest inacc
  have last : V.app h k ≠ V.empty := by
    have ik : V.mem i k := step.symm ▸ at_top V i
    have hk := new.2.1 i _ ik (fm.2 _ ik).2
    rw [step,map_at hm hk]
    exact Scope.nonempty_pair V _ _
  have graph := Scope.selected_graph_prefix kw hm cutA last
  have minusRead : Scope.SelectedDcpMinus V δ Atoms.types Codes Raw Names F Low
      (V.app Tower β) S₁ SLow Largest Inside u τ (V.succ k) (V.app Lq τ) (V.app Bq τ) (V.app Lower τ) := by
    rw [upper] at hm ⊢
    exact Scope.Minus.selected_minus_cut wood.1 lev oθ tower scope db td prod finite freeLift
      sy rf book gl dec lo (frozen _ _ scope (below_top db) newSat) (full τ td) (agree τ td).1
      hm cutA tables dm am ut ud qw ua cut (agree τ td).2 (upperTruth τ td)
      (Scope.full_registered (agree τ td).1 tests.1)
      (Scope.full_registered (agree τ td).1 tests.2.1) (lowTruth τ td)
  have graphRead : ∀ j, V.mem j δ → ∃ α E₀, V.mem j α ∧ V.mem α δ ∧ V.mem τ α ∧ Inaccessible V α ∧
      DerivedLowerAt V Low δ W θ τ j α Signed Lq Lower E₀ ∧
      ScopedCanonicalPackedStrengthNames V Low (V.app Tower β) V.omega Par Var β
        j a τ α E₀ (V.power PP) (Frame.child V) (Frame.masks V) EncName namedδ δ := by
    rw [upper] at hm graph derived ⊢
    exact (Scope.original_stretch_true wood.1 lev oθ tower scope db ht sy finite book.enc
      pool prod freeLift full (fun _ id => (agree _ id).1) qw cutA lowTruth gl dec lo rf hm derived).2 graph
  exact ⟨τ,u,z₀t,td,ht,strong,derived,lowerδ,minusRead,graphRead,ut,ud,ua,ue,cut,short,ex,elastic,
    stock,packetAt,mc,(auth _ _ _).mpr member,stretch,rankedTests,elastic.mpr tests,
    edge stock packetAt mc frame tests.2.2.2⟩

end IU13B1.RankClock.Rule5
