import IU13BNativeRule5MountRoot
import IU13BNativeRule5MountMove
import IU13BNativeRule5MountNarrow
import IU13BNativeRule5MountFull
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 80000000
set_option maxRecDepth 10000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.RankClock.Rule5
open IU13B1.NativeGstar.Rule5Mount
variable {V : ZFCModel.{0}}

/-- First choose the complete stock, satisfaction function, guarded
test registries, atoms, exact successor-arity realization and Exceeds
relation. Only then quantify over the two kinds of selected history.
All subsequent choices are made with these same data. -/
theorem original_phase_A_game
    {δ W θ Tower Tree T Clock K νL Pool Par : V.obj}
    (wood : Woodin V δ) (lev : levels V δ W)
    (oθ : V.Ordinal θ) (tower : levels V θ Tower)
    (anchorBound : V.mem (V.succ νL) (V.succ θ)) (anchorAbove : V.mem δ νL)
    (pool : V.sub (V.app W δ) Pool) (parδ : V.mem Par (V.app W δ))
    (clk : IU13B1.NativeGstar.GStarBinaryClock V Clock)
    (padded : ∀ p, V.mem p Tree ↔ IU13B1.NativeProjection.VacuousNode V T K p)
    (Subtype High Cap : V.obj) :
    let Rank := Tower
    let Ranks := V.succ θ
    let Top := V.app Tower θ
    ∃ PP Raw F EncName Names Var namedδ Global Codes Free EL ER ML MR Mk Fl Fr Bdy
      Marks Sats Bound SAnchor Largest Inside Inacc Stretch,
    ∃ Atoms : IU13B2.Dyadic.InternalTree.Loom.GStarAtoms V, ∃ Payload Lang Cells Pairs Real,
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
      (∀ v a b, Atoms.node v a b ↔ IU13B1.NativeGstar.ActualPayloadNode V Payload Marks v a b) ∧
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
      ∀ rankX, V.mem rankX δ →
      ∃ d J Z Kraw append raw, Mounted V Atoms Payload Marks rankX d ∧
        RawTables V Atoms d J Z Kraw append raw ∧
      ∀ κ x y F₀ D C π L, V.Ordinal κ → V.mem δ κ →
        IU13B1.NativeProjection.OrdinalGameTree V F₀ D κ C →
        IU13B1.NativeProjection.PackedGameTree V π C T →
        IU13B1.NativeProjection.PackedGameBranch V κ T x y →
        V.Rel T V.omega L (IU13B1.NativeProjection.PackedLength V) →
        V.Map L T V.omega → V.Map K T V.omega →
        (∀ v, V.mem v T → V.app K v = V.app Clock (V.app L v)) →
      Root V Atoms d δ W θ Tower Tree T K Sats νL x y Codes Free Largest Inside Inacc Stretch Payload
        Marks Raw Names F PP Par Var EncName namedδ rankX ∧
      Move V Atoms d δ W θ Tower Tree T Clock K Sats x y Codes Free Largest Inside Inacc Stretch Payload
        Marks Real Raw Names F PP Par Var EncName namedδ rankX := by
  intro Rank Ranks Top
  obtain ⟨PP,Raw,F,EncName,Names,Var,namedδ,Global,Codes,Free,EL,ER,ML,MR,Mk,Fl,Fr,Bdy,
    Marks,Sats,Bound,SAnchor,Largest,Inside,Inacc,Stretch,B,Payload,Lang,Cells,Pairs,Real,
    sy,rf,finite,book,gl,prod,freeLift,dec,nodeReg,sats,eval,anchor,regTests,tables,cells,pairs,real,ext,
    roots,am,pm,auth,stockRead,lmLang,langs,dm,inputAlphabet,stEq,hiEq,capEq,sub,succ,laws⟩ :=
    original_branch_game wood lev oθ tower anchorBound anchorAbove pool parδ clk padded Subtype High Cap
  refine ⟨PP,Raw,F,EncName,Names,Var,namedδ,Global,Codes,Free,EL,ER,ML,MR,Mk,Fl,Fr,Bdy,
    Marks,Sats,Bound,SAnchor,Largest,Inside,Inacc,Stretch,native B,Payload,Lang,Cells,Pairs,Real,
    sy,rf,finite,book,gl,prod,freeLift,dec,nodeReg,sats,eval,anchor,regTests,tables,cells,pairs,real,ext,
    roots,am,pm,auth,stockRead,lmLang,langs,dm,inputAlphabet,stEq,hiEq,capEq,sub,succ,?_⟩
  intro rankX xd
  obtain ⟨d,m⟩ := actual_book (native B) rankX pm auth
  obtain ⟨J,Z,Kraw,append,raw,tabs⟩ := m.raw_tables
  refine ⟨d,J,Z,Kraw,append,raw,m,tabs,?_⟩
  intro κ x y F₀ D C π L ok dk ty pt br lr lm km clock
  have clkK := HistoryMark.clocked_of_length (D:=Clock) lr lm km clock
  have brδ := IU13B1.NativeProjection.narrow_packed_branch wood.1 ok dk ty pt br
  obtain ⟨root,move⟩ := laws δ x y clkK brδ (.inl (fun _ h => h))
  obtain ⟨_,tm⟩ := tower.1
  exact ⟨mounted_root m root xd, mounted_move m move xd clk inputAlphabet tm sats lmLang pm real⟩

end IU13B1.RankClock.Rule5
