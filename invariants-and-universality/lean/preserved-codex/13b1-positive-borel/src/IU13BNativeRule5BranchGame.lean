import IU13BNativeRule5BranchLaws
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 80000000
set_option maxRecDepth 10000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.RankClock.Rule5
open HistoryMark
variable {V : ZFCModel.{0}}

/-- First choose the complete stock, satisfaction function, guarded
test registries, atoms, exact successor-arity realization and Exceeds
relation. Only then quantify over the two kinds of selected history.
All subsequent choices are made with these same data. -/
theorem original_branch_game
    {δ W θ Tower Tree T Clock K νL Pool Par : V.obj}
    (wood : Woodin V δ) (lev : levels V δ W)
    (oθ : V.Ordinal θ) (tower : levels V θ Tower)
    (anchorBound : V.mem (V.succ νL) (V.succ θ)) (anchorAbove : V.mem δ νL)
    (pool : V.sub (V.app W δ) Pool) (parδ : V.mem Par (V.app W δ))
    (clk : GStarBinaryClock V Clock)
    (padded : ∀ p, V.mem p Tree ↔ VacuousNode V T K p)
    (Subtype High Cap : V.obj) :
    let Rank := Tower
    let Ranks := V.succ θ
    let Top := V.app Tower θ
    ∃ PP Raw F EncName Names Var namedδ Global Codes Free EL ER ML MR Mk Fl Fr Bdy
      Marks Sats Bound SAnchor Largest Inside Inacc Stretch,
    ∃ Atoms : GStarAtoms V, ∃ Payload Lang Cells Pairs Real,
      Frame.Syntax V PP Raw ∧ Scope.RawFree V Raw Var F ∧
      Scope.FiniteNames V EncName Pool Names ∧ Scope.AddressBook V EncName Var namedδ ∧
      (∀ j x, V.atPair Global j x ↔ j = namedδ ∧ x = δ) ∧
      V.Product Raw Names Codes ∧
      (∀ c m, V.mem c Raw → V.mem m Names → ∀ i,
        V.atPair Free (V.ordered c m) i ↔ V.mem i V.omega ∧ V.atPair F c i) ∧
      Scope.RawDecoders V Raw EL ER ML MR Mk Fl Fr Bdy ∧
      Scope.NodeRegistration V T Clock Codes Marks Raw F EL ER ML MR Mk Var Global Fl Bdy EncName ∧
      V.Map Sats Ranks Bound ∧
      (∀ ν S, V.mem ν Ranks → V.atPair Sats ν S →
        Scope.FrozenGlobal V (V.app Tower ν) Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S) ∧
      V.atPair Sats (V.succ νL) SAnchor ∧
      Scope.Registries V δ W (V.app Tower (V.succ νL)) (V.app Tower νL) PP Par Var EncName
        namedδ Codes Free SAnchor Largest Inside Inacc Stretch ∧
      Rule5DcpTables V Atoms.types δ Codes Atoms.domain Atoms.arity Payload Free
        Largest Inside Inacc Stretch Atoms.elastic ∧
      V.Product V.omega Top Cells ∧ V.Product Ranks (V.power Cells) Pairs ∧
      V.Rel Atoms.types Pairs Real
        (NativeRule6RankRealized V V.omega Rank Atoms.arity Lang Payload Sats) ∧
      V.Rel Atoms.types Atoms.types Atoms.exceeds
        (NativeActualRankExceeds V Atoms.arity Atoms.domain Rank Real) ∧
      (∀ u, V.mem u Atoms.root ↔ V.mem u Atoms.types ∧
        RootRealized V V.omega V.empty V.one V.two Tree νL Rank Sats Lang Atoms.arity Payload u) ∧
      V.Map Atoms.arity Atoms.types V.omega ∧ V.Map Payload Atoms.types (V.power Codes) ∧
      (∀ v a b, Atoms.node v a b ↔ ActualPayloadNode V Payload Marks v a b) ∧
      (∀ d a b, V.mem d δ → V.mem a V.omega → V.sub b Codes →
        V.mem (token V d a b) (V.app W δ) →
          V.mem (token V d a b) Atoms.types ∧ V.atPair Atoms.domain (token V d a b) d ∧
          V.atPair Atoms.arity (token V d a b) (V.succ a) ∧ V.atPair Payload (token V d a b) b) ∧
      V.Map Lang Atoms.types (V.power Codes) ∧
      (∀ u d a, V.mem u Atoms.types → V.atPair Atoms.domain u d → V.atPair Atoms.arity u a →
        ∀ p, V.mem p (V.app Lang u) ↔
          (V.mem p Codes ∧ ordinaryFrozenLanguagePair V (V.app W d) d p) ∧ Rule5FreeInPrefix V Free p a) ∧
      V.Map Atoms.domain Atoms.types δ ∧ Atoms.X = V.two ∧
      Atoms.subtype = Subtype ∧ Atoms.high = High ∧ Atoms.cap = Cap ∧
      V.sub Atoms.types (V.app W δ) ∧
      (∀ u, V.mem u Atoms.types → ∃ q, V.mem q V.omega ∧ V.atPair Atoms.arity u (V.succ q)) ∧
      ∀ κ x y, Clocked V T Clock K → PackedGameBranch V κ T x y →
        (V.sub κ δ ∨ V.sub T (V.app W δ)) →
      BranchRootLaw V Atoms δ W θ Tower Tree T K Rank Sats νL x y Codes Free Largest Inside Inacc Stretch Payload Marks Raw
      Names F PP Par Var EncName namedδ ∧
      BranchMoveLaw V Atoms δ W θ Tower Tree T Clock K Rank Sats Ranks x y Codes Free Largest Inside Inacc Stretch Payload
      Marks Lang Raw Names F PP Par Var EncName namedδ := by
  intro Rank Ranks Top
  obtain ⟨PP,Raw,F,EncName,Names,Var,namedδ,Global,Codes,Free,EL,ER,ML,MR,Mk,Fl,Fr,Bdy,
    sy,rf,finite,_,book,gl,_,varδ,encδ,prod,freeLift,dec,_,_,nodes⟩ :=
    Scope.syntax_stock wood.1 lev pool parδ
  obtain ⟨Marks,nodeReg⟩ := nodes T Clock
  obtain ⟨Sats,Bound,sats,eval⟩ := Scope.frozen_global_bank sy prod dec tower Par Var Global
  have frozen := fun ν S (ok : V.mem ν (V.succ θ)) (_ : V.mem δ ν) => eval ν S ok
  have anchor := (sats.2 _ anchorBound).2
  obtain ⟨Largest,Inside,Inacc,Stretch,regTests⟩ :=
    Scope.registries_exist wood.1 lev oθ tower anchorBound anchorAbove sy book parδ varδ encδ
      Codes Free (V.app Sats (V.succ νL))
  obtain ⟨Atoms,Payload,Lang,Cells,Pairs,Real,tables,cells,pairs,real,ext,roots,am,pm,auth,
    stockRead,lmLang,langs,dm,inputAlphabet,stEq,hiEq,capEq,sub,succ⟩ :=
    original_gstar_registry lev Rank Sats Tree νL Ranks Top Codes Free
      Largest Inside Inacc Stretch Marks Subtype High Cap
  refine ⟨PP,Raw,F,EncName,Names,Var,namedδ,Global,Codes,Free,EL,ER,ML,MR,Mk,Fl,Fr,Bdy,
    Marks,Sats,Bound,_,Largest,Inside,Inacc,Stretch,Atoms,Payload,Lang,Cells,Pairs,Real,
    sy,rf,finite,book,gl,prod,freeLift,dec,nodeReg,sats,eval,anchor,regTests,
    tables,cells,pairs,real,ext,roots,am,pm,auth,stockRead,lmLang,langs,dm,inputAlphabet,
    stEq,hiEq,capEq,sub,succ,?_⟩
  intro κ x y clock br bound
  obtain ⟨_,tmaps⟩ := tower.1
  have rank {i} (ir : V.mem i Ranks) := (tmaps.2 _ ir).2
  have sat {i} (ir : V.mem i Ranks) := (sats.2 _ ir).2
  have toTop {i} (ir : V.mem i Ranks) : V.sub (V.app Tower i) Top := by
    rcases (V.mem_succ _ _).mp ir with lt | rfl
    · exact tower.mono oθ (at_top _ _) lt
    · exact fun _ h => h
  constructor
  · intro PrevT LensT WordsT SubtypesT InputsT H Length Prev Lens Words Subtypes Inputs rankX hist
      n prev lens words subtypes xs lengthMap prevMap lensMap wordMap subtypeMap
      inputMap hh ln pv lr wr sr xr nw xm sm prevOK treeLower xd U S SLow
    have νr := below_top (below_le oθ anchorBound (at_top _ _))
    have nu := tower.ordinals oθ anchorBound _ (at_top _ _)
    obtain ⟨g,gm,treeSlot,nuSlot,_⟩ :=
      root_assignment (tower.mono oθ anchorBound (at_top _ _) _ treeLower) nu nu
    refine ⟨g,gm,treeSlot,nuSlot,?_⟩
    exact original_legal_branch_root Atoms tables roots am pm auth lengthMap prevMap lensMap
      wordMap subtypeMap inputMap hh ln pv lr wr sr xr nw xm sm prevOK (rank anchorBound)
      (sat anchorBound) gm treeSlot nuSlot stockRead lmLang langs wood lev oθ tower
      anchorBound anchorAbove rfl (rank νr) (sat νr) treeLower prod finite dm xd freeLift
      inputAlphabet pool clk clock br bound padded sy rf book gl parδ varδ encδ dec anchorBound
      anchorAbove anchor frozen nodeReg regTests
  · intro PrevT LensT WordsT SubtypesT InputsT H Length Prev Lens Words Subtypes Inputs rankX hist
      n l k t s prev lens words subtypes xs i branch WordStock β g f Γ m
      lengthMap prevMap lensMap wordMap subtypeMap inputMap hh ln pv lr wr sr xr nw lm wm sm
      len step om tm bm oldRead newRead xm ss sread wA prevOK ηr db gm oldTruth fm old
      treeLower pairsLower xd mw clockAt read Low S₁ SLow
    have b₂ := below_top (below_le oθ ηr (at_top _ _))
    have νr := below_top (below_le oθ b₂ (at_top _ _))
    have bθ := below_le oθ νr (at_top _ _)
    have b₀ := below_top bθ
    have incl := tower.mono oθ νr (at_top _ _)
    have beta := tower.ordinals oθ νr _ (at_top _ _)
    have kw : V.mem k V.omega := clockAt.symm ▸ (clk.1.2 _ mw).1
    obtain ⟨h,hm,new,_⟩ := native_rule6_assignment_with_padding kw fm (fun _ u => u)
      (incl _ treeLower) (fun j jk => incl _ (pairsLower j jk)) beta beta
    obtain ⟨v,lb,rb,z,a,p,r,vd,eq,vt,tk,bl,brt⟩ := original_branch_node wood.1 lev clock br bound mw
    refine ⟨h,hm,new,v,lb,rb,z,a,p,r,vd,eq,vt,tk,bl,brt,?_⟩
    have ut := (sm.2 _ (pair_domain lm len).1).1
    have bits := fun j jm =>
      And.intro (((read j jm).1).trans (bl.2 j jm).symm)
        (((read j jm).2).trans (brt.2 j jm).symm)
    exact original_legal_nonroot_move Atoms tables cells pairs real ext am pm auth lengthMap
      prevMap lensMap wordMap subtypeMap inputMap hh ln pv lr wr sr xr nw lm wm sm len step om
      tm bm oldRead newRead xm ss sread wA prevOK (ord_mem oθ bθ) νr ηr (toTop νr) (toTop ηr)
      (rank νr) (rank ηr) (lmLang.2 _ ut).2 (pm.2 _ ut).2 (sat ηr) (sat νr) gm hm oldTruth
      fm old new stockRead lmLang langs wood lev oθ tower νr db rfl (rank b₀) (sat b₀) treeLower
      pairsLower prod finite dm xd freeLift inputAlphabet vd pool clk mw clockAt eq vt tk
      padded bits sy rf book gl parδ varδ encδ dec anchorBound anchorAbove anchor frozen
      nodeReg regTests

end IU13B1.RankClock.Rule5
