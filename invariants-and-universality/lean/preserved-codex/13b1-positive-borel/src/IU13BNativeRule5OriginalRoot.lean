import IU13BNativeRule5DcpMinus
import IU13BNativeRule5UniformTruth
import IU13BNativeRule5LanguageCutoff
import IU13BNativeRule5FiniteMark
import IU13BNativeRule5ParseNames
import IU13BNativeRule5DeriveMoving
import IU13BNativeRule5RegisterHistoryRoot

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
theorem original_legal_root_move
    (Atoms : GStarAtoms V)
    {PrevT LensT WordsT SubtypesT InputsT H Payload Marks Length Prev Lens Words
      Subtypes Inputs rankX δ Codes Free Largest Inside Inacc Stretch
      Rank Lang Sats W Raw Names Pool EncName F θ Tower SLow hist n prev lens words subtypes xs
      νL U S g Tree T Clock K
      EL ER ML MR Mk Par Var Global Fl Fr Bdy PP namedδ : V.obj}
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
    (sm : V.Map subtypes n Atoms.types)
    (prevOK : n ≠ V.empty → V.mem prev Atoms.types)
    (rank : V.atPair Rank (V.succ νL) U) (sat : V.atPair Sats (V.succ νL) S)
    (gm : V.Map g V.omega U) (treeSlot : V.atPair g V.empty Tree) (nuSlot : V.atPair g V.one νL)
    (stockRead : ∀ d a b, V.mem d δ → V.mem a V.omega → V.sub b Codes → V.mem (token V d a b) (V.app W δ) →
      V.mem (token V d a b) Atoms.types ∧ V.atPair Atoms.domain (token V d a b) d ∧
      V.atPair Atoms.arity (token V d a b) (V.succ a) ∧ V.atPair Payload (token V d a b) b)
    (lmLang : V.Map Lang Atoms.types (V.power Codes))
    (langs : ∀ u d a, V.mem u Atoms.types → V.atPair Atoms.domain u d → V.atPair Atoms.arity u a →
      ∀ p, V.mem p (V.app Lang u) ↔ (V.mem p Codes ∧ ordinaryFrozenLanguagePair V (V.app W d) d p) ∧ Rule5FreeInPrefix V Free p a)
    (wood : Woodin V δ) (lev : levels V δ W)
    (oθ : V.Ordinal θ) (tower : levels V θ Tower)
    (scope : V.mem (V.succ νL) (V.succ θ)) (db : V.mem δ νL)
    (upper : U = V.app Tower (V.succ νL))
    (rankRead : V.atPair Rank νL (V.app Tower νL)) (lowSat : V.atPair Sats νL SLow)
    (treeLower : V.mem Tree (V.app Tower νL))
    (prod : V.Product Raw Names Codes)
    (finite : Scope.FiniteNames V EncName Pool Names)
    (dm : V.Map Atoms.domain Atoms.types δ) (xd : V.mem rankX δ)
    (freeLift : ∀ c m, V.mem c Raw → V.mem m Names → ∀ i,
      V.atPair Free (V.ordered c m) i ↔ V.mem i V.omega ∧ V.atPair F c i)
    (inputAlphabet : Atoms.X = V.two)
    (pool : V.sub (V.app W δ) Pool)
    (clk : GStarBinaryClock V Clock)
    (vt : V.mem (emptyPackedRoot V) T) (tk : V.atPair K (emptyPackedRoot V) V.empty)
    (padded : ∀ p, V.mem p Tree ↔ VacuousNode V T K p)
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
      V.atPair Marks (V.ordered V.empty V.empty) mark ∧
      Rule5FreeInPrefix V Free mark V.two ∧
      (V.atPair S mark g ↔ V.mem (V.ordered (emptyPackedRoot V) (V.ordered V.empty V.empty)) Tree) ∧
      V.mem (V.ordered (emptyPackedRoot V) (V.ordered V.empty V.empty)) Tree ∧
    ∃ A, V.Rel H Moves A (CodedHistoryII V V.omega V.empty Atoms.X Atoms.types Atoms.arity
      Atoms.domain Atoms.elastic Atoms.root Atoms.exceeds Payload Marks Ranked
      Length Prev Lens Words Subtypes Inputs rankX) ∧
      OriginalIIRowRead V Atoms hist Moves A Ranked Length rankX (V.app Prev hist)
        (V.app Lens hist) (V.app Words hist) (V.app Subtypes hist) (V.app Inputs hist) ∧
    RankInaccessibleAt V U δ ∧
    (∀ r, sharpClassSat V.mem (fun y => V.mem y U) r nativeLargestFormula) ∧
    (∀ i, V.mem i V.one → ∃ y, V.mem y U ∧ V.mem (V.app g i) y) ∧
    ∃ a L B R P Lq Bq Lower Truth Cut Signed,
      V.atPair Rank νL (V.app Tower νL) ∧ V.atPair Sats νL SLow ∧
      NativePaddedDcpPrefix V (V.app Tower νL) V.omega V.empty V.one g a ∧
      (∀ i, V.mem i V.one → V.app a i = V.app g i) ∧
      V.Map L δ (V.power Codes) ∧ V.Map B δ (V.power Codes) ∧
      (∀ i, V.mem i δ → ∀ p, V.mem p (V.app L i) ↔
        V.mem p Codes ∧ ordinaryFrozenLanguagePair V (V.app W i) i p) ∧
      (∀ i, V.mem i δ → typeTruth V (V.app L i) S g (V.app B i)) ∧
      V.sub R Raw ∧ V.Product R Names P ∧
      (∀ p, V.mem p P ↔ V.mem p Codes ∧ Rule5FreeInPrefix V Free p V.one) ∧
      V.Map Lq δ (V.power P) ∧ V.Map Bq δ (V.power P) ∧
      (∀ i, V.mem i δ →
        (∀ p, V.mem p (V.app Lq i) ↔ V.mem p (V.app L i) ∧ Rule5FreeInPrefix V Free p V.one) ∧
        (∀ p, V.mem p (V.app Bq i) ↔ V.mem p (V.app B i) ∧ Rule5FreeInPrefix V Free p V.one)) ∧
      (∀ i, V.mem i δ → typeTruth V (V.app Lq i) S g (V.app Bq i)) ∧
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
            DerivedLowerAt V U δ W θ τ j α Signed Lq Lower E₀) ∧
          V.mem (V.app Lower τ) (V.app W δ) ∧
          Scope.SelectedDcpMinus V δ Atoms.types Codes Raw Names F U (V.app Tower νL)
            S SLow Largest Inside u τ V.one (V.app Lq τ) (V.app Bq τ) (V.app Lower τ) ∧
          (∀ j, V.mem j δ → ∃ α E₀, V.mem j α ∧ V.mem α δ ∧ V.mem τ α ∧ Inaccessible V α ∧
            DerivedLowerAt V U δ W θ τ j α Signed Lq Lower E₀ ∧
            ScopedCanonicalPackedStrengthNames V U (V.app Tower νL) V.omega Par Var νL
              j a τ α E₀ (V.power PP) (Frame.child V) (Frame.masks V) EncName namedδ δ) ∧
          V.mem u Atoms.types ∧ V.atPair Atoms.domain u τ ∧ V.atPair Atoms.arity u V.two ∧
          u = token V τ V.one (V.app Payload u) ∧
          (∀ p, V.mem p (V.app Payload u) ↔ V.mem p (V.app B τ) ∧ Rule5FreeInPrefix V Free p V.two) ∧
          (∀ p, V.mem p (V.app Bq τ) ↔ V.mem p (V.app Payload u) ∧ Rule5FreeInPrefix V Free p V.one) ∧
          V.mem u Atoms.root ∧
          (V.mem u Atoms.elastic ↔ Rule5Tests V Free V.one (V.app Lq τ) S g Largest Inside Inacc Stretch) ∧
          V.mem (IITriple V V.empty V.empty u) Moves ∧
            (∃ pkt w x, V.atPair Ranked hist pkt ∧ RoundFields V pkt n V.empty V.empty V.empty u w x V.empty) ∧
          V.mem mark (V.app L τ) ∧ Atoms.node u V.empty V.empty ∧
          Scope.OriginalStretch V U Par Var (V.app W V.omega) V.one τ (V.power PP)
            (Frame.child V) (Frame.masks V) EncName namedδ δ g ∧
          Scope.RankedTests V W τ V.one (V.app Lq τ) (V.app Bq τ) (V.app Payload u) S g
            Largest Inside Inacc Stretch ∧
          V.mem u Atoms.elastic ∧ V.atPair A hist (IITriple V V.empty V.empty u) := by
  obtain ⟨Requests,c,z,j,zi,slotPos,slotAddr,req,reg,cr,free,noLeft,noBody,
    noEq,noMk,ml,mr,reserved,slot,fresh,clean⟩ := nodeReg
  have lo := frozen νL SLow (below_top (below_le oθ scope (at_top _ _))) db lowSat
  have upperEval := frozen _ _ scope (below_top db) sat
  rw [← upper] at upperEval
  obtain ⟨LF,RF,BF,E,D,Atomic,Left,Right,Q,Body,leftEdges,_,bodyEdges,env,nodes,
    atomic,left,_,quant,_,_,truth⟩ := upperEval
  have en := book.enc
  have rawδ := Scope.parse_raw_rank wood.1 lev sy
  have names := finite.bound en
  have dict := fun a (ap : V.mem a Pool) => finite.singleton slotPos slotAddr ap
  obtain ⟨Moves,Packets,Ranked,moves,packets,ranked⟩ :=
    original_history_registers V H Length Inputs Atoms.types Atoms.X
  have emp (Y : V.obj) : V.Map V.empty V.empty Y :=
    ⟨fun _ h => (V.laws.empty_spec _ h).elim,fun _ h => (V.laws.empty_spec _ h).elim⟩
  have sub0 : V.sub V.empty V.empty := fun _ h => h
  have zero := V.laws.infinity.1.1
  have vd : V.mem (emptyPackedRoot V) (V.app W δ) :=
    pack_node_rank wood.1 lev zero sub0 sub0 sub0 sub0 sub0 (emp V.omega) (rank_omega_mem wood.1 lev)
  have x0 : V.mem V.empty Atoms.X := by
    rw [inputAlphabet]
    exact (V.mem_succ _ _).mpr (.inl ((V.mem_succ _ _).mpr (.inr rfl)))
  obtain ⟨mark,ξ,marked,markFree,nodeRead,node,ξd,registration⟩ :=
    selected_finite_mark (l := V.empty) (r := V.empty) (b := V.empty) (u := V.empty)
      (p := V.empty) (g := V.empty) wood.1 lev vd pool prod dict freeLift req reg
      clk zero clk.2.1.symm rfl vt (clk.2.1.symm ▸ tk) padded (emp V.omega)
      (inputAlphabet ▸ xm) (emp V.two) (fun _ h => (V.laws.empty_spec _ h).elim)
      (fun _ h => (V.laws.empty_spec _ h).elim) gm treeSlot env nodes
      leftEdges bodyEdges atomic left quant truth cr free noLeft noBody noEq noMk
      ml mr reserved slot fresh clean
  obtain ⟨A,phase,row,inacc,largest,inside,a,L,B,R,P,Lq,Bq,Lower,Truth,Cut,Signed,
    rankAt,satAt,cutA,priorA,ll,bb,full,upperTruth,sub,pr,pc,ls,bs,agree,
    small,lowMap,lowTruth,rows,oldcut,tags,bank,select⟩ :=
    lower_cofinal_root_move Atoms (Moves := Moves) (Ranked := Ranked) tables
      roots am pm auth lengthMap prevMap lensMap wordMap subtypeMap inputMap hh ln pv lr wr sr xr
      nw xm sm prevOK rank sat gm treeSlot nuSlot stockRead lmLang langs wood lev oθ tower scope db
      upper rankRead lowSat treeLower rawδ prod names dm xd freeLift marked markFree nodeRead node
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
  obtain ⟨τ,u,rt,td,ht,strong,supports,lowerδ,minus,ut,ud,ua,ue,cut,short,root,elastic,edge⟩ :=
    select r₀ rd₀
  have rawLow : V.sub Raw (V.app W τ) := fun _ rr =>
    lev.mono od (below_top td) ((ord_mem od td).1 _ rt _ br) _ (rsub _ rr)
  obtain ⟨zt,xt⟩ := dominates τ td ((ord_mem od td).1 _ rt _ gr)
  obtain ⟨stock,packetAt⟩ :=
    root_register_read moves packets ranked hh ln xr nw xm x0 ut
  have mc := registration τ xt td _ (full τ td)
  have member := selected_payload_mark marked markFree nodeRead node mc (upperTruth τ td) cut
  obtain ⟨z₀t,part,vart,enct⟩ := cutoff _ td zt
  have derived : ∀ j, V.mem j δ → ∃ α E₀, V.mem j α ∧ V.mem α δ ∧ V.mem τ α ∧ Inaccessible V α ∧
      V.mem (derivedCutoff V α) δ ∧ Strength V δ Signed τ (derivedCutoff V α) ∧
      DerivedLowerAt V U δ W θ τ j α Signed Lq Lower E₀ := by
    intro i₀ iδ
    obtain ⟨α,ia,ad,ta,ha,cd,st⟩ := supports i₀ iδ
    obtain ⟨E₀,test⟩ := derive_moving_lower wood.1 lev oθ tower scope db upper td rawLow sub pr
      names full pc (fun _ h0 => (agree _ h0).1) lowTruth rows tags ia ad ta ha cd st
    exact ⟨α,E₀,ia,ad,ta,ha,cd,st,test⟩
  have qw : V.mem V.one V.omega := V.laws.infinity.1.2 _ V.laws.infinity.1.1
  obtain ⟨stretch,frame,tests,rankedTests⟩ :=
    Scope.uniform_selected_tests wood.1 lev oθ tower scope db ht sy finite book pool prod
      freeLift full (fun _ id => (agree _ id).1) qw cutA lowTruth gl dec lo rf gm
      derived upper td part vart enct anchorBound anchorAbove anchor
      (fun _ _ sc ds => frozen _ _ sc (below_top ds)) regTests sat (small τ td) short largest inacc
  have last : V.app g V.empty ≠ V.empty := by
    rw [map_at gm treeSlot]
    exact fun eq => V.laws.empty_spec _ (eq ▸ node)
  have graph := Scope.selected_graph_prefix V.laws.infinity.1.1 gm cutA last
  have minusRead : Scope.SelectedDcpMinus V δ Atoms.types Codes Raw Names F U
      (V.app Tower νL) S SLow Largest Inside u τ V.one (V.app Lq τ) (V.app Bq τ) (V.app Lower τ) := by
    rw [upper] at gm ⊢
    exact Scope.Minus.selected_minus_cut wood.1 lev oθ tower scope db td prod finite freeLift
      sy rf book gl dec lo (frozen _ _ scope (below_top db) sat) (full τ td) (agree τ td).1
      gm cutA tables dm am ut ud qw ua cut (agree τ td).2 (upperTruth τ td)
      (Scope.full_registered (agree τ td).1 tests.1)
      (Scope.full_registered (agree τ td).1 tests.2.1) (lowTruth τ td)
  have graphRead : ∀ j, V.mem j δ → ∃ α E₀, V.mem j α ∧ V.mem α δ ∧ V.mem τ α ∧ Inaccessible V α ∧
      DerivedLowerAt V U δ W θ τ j α Signed Lq Lower E₀ ∧
      ScopedCanonicalPackedStrengthNames V U (V.app Tower νL) V.omega Par Var νL
        j a τ α E₀ (V.power PP) (Frame.child V) (Frame.masks V) EncName namedδ δ := by
    rw [upper] at gm graph derived ⊢
    exact (Scope.original_stretch_true wood.1 lev oθ tower scope db ht sy finite book.enc
      pool prod freeLift full (fun _ id => (agree _ id).1) qw cutA lowTruth gl dec lo rf gm derived).2 graph
  exact ⟨τ,u,z₀t,td,ht,strong,derived,lowerδ,minusRead,graphRead,ut,ud,ua,ue,cut,short,root,elastic,
    stock,packetAt,mc,(auth _ _ _).mpr member,stretch,rankedTests,elastic.mpr tests,
    edge stock packetAt mc frame tests.2.2.2⟩

end IU13B1.RankClock.Rule5
