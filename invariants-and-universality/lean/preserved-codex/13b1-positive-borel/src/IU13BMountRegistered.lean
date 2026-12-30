import IU13BMountMountClock
import IU13BMountAbove
import IU13BNativeRule5BranchGame
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.RankClock IU13B1.RankClock.Rule5
variable {Clock K Tree θ Tower νL Pool Par Subtype High Cap : M.obj}

set_option maxRecDepth 10000
set_option maxHeartbeats 80000000

def Registered (V : ZFCModel.{0})
    (δ W θ Tower Tree T Clock K νL Pool Par Subtype High Cap : V.obj)
    (Pay : V.obj → V.obj → Prop) :=
    let Rank := Tower
    let Ranks := V.succ θ
    let Top := V.app Tower θ
    ∃ PP Raw F EncName Names Var namedδ Global Codes Free EL ER ML MR Mk Fl Fr Bdy
      Marks Sats Bound SAnchor Largest Inside Inacc Stretch,
    ∃ Atoms : Rule5.GStarAtoms V, ∃ Payload Lang Cells Pairs Real,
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
      ∀ x y, real V x → real V y → Pay x y →
      BranchRootLaw V Atoms δ W θ Tower Tree T K Rank Sats νL x y Codes Free Largest Inside Inacc Stretch Payload Marks Raw
      Names F PP Par Var EncName namedδ ∧
      BranchMoveLaw V Atoms δ W θ Tower Tree T Clock K Rank Sats Ranks x y Codes Free Largest Inside Inacc Stretch Payload
      Marks Lang Raw Names F PP Par Var EncName namedδ

def Program (M : ZFCModel.{0})
    (δ W Clock Pool Par Subtype High Cap π C : M.obj)
    (Pay : M.obj → M.obj → Prop) :=
  ∃ T L K Tree νL θ Tower, M.Ordinal θ ∧ levels M θ Tower ∧ M.mem (M.succ νL) (M.succ θ) ∧
    M.mem δ νL ∧ M.mem Tree (M.app Tower νL) ∧ PackedGameTree M π C T ∧ M.Rel T M.omega L (HistoryMark.PackedLength M) ∧
    M.Map L T M.omega ∧ M.Map K T M.omega ∧ (∀ v, M.mem v T → M.app K v = M.app Clock (M.app L v)) ∧
    HistoryMark.Clocked M T Clock K ∧ (∀ p, M.mem p Tree ↔ HistoryMark.VacuousNode M T K p) ∧
    (∀ x y, real M x → real M y → (Pay x y ↔ HistoryMark.PackedGameBranch M δ T x y)) ∧
    Registered M δ W θ Tower Tree T Clock K νL Pool Par Subtype High Cap Pay

theorem register_sign {Pay : M.obj → M.obj → Prop}
    (wood : Woodin M δ) (lev : levels M δ W)
    (pool : M.sub (M.app W δ) Pool) (parδ : M.mem Par (M.app W δ))
    (clk : HistoryMark.GStarBinaryClock M Clock)
    (Subtype High Cap : M.obj)
    (o : M.Ordinal κ) (dk : M.mem δ κ)
    (tree : OrdinalGameTree M F d κ C) (grid : Grid M π)
    (sign : ∀ x y, real M x → real M y → (GameTreeProjects M π κ C x y ↔ Pay x y)) :
    Program M δ W Clock Pool Par Subtype High Cap π C Pay := by
  obtain ⟨T,t⟩ := exists_packedGameTree M π C
  obtain ⟨L,K,Tree,lm,ln,km,read,clock,pad⟩ := mount_clock t clk
  obtain ⟨νL,θ,Tower,oθ,tower,anchorBound,anchorAbove,low⟩ := above wood.1.1.1 Tree
  have coded x y (hx : real M x) (hy : real M y) :
      Pay x y ↔ HistoryMark.PackedGameBranch M δ T x y :=
    (sign x y hx hy).symm.trans (genuine_packed o wood.1 dk tree grid t).symm
  obtain ⟨PP,Raw,F₀,EncName,Names,Var,namedδ,Global,Codes,Free,EL,ER,ML,MR,Mk,Fl,Fr,Bdy,
    Marks,Sats,Bound,Anchor,Largest,Inside,Inacc,Stretch,Atoms,Payload,Lang,Cells,Pairs,Real,
    sy,rf,finite,book,gl,prod,freeLift,dec,nodeReg,sats,ev,anchor,regTests,
    tables,cells,pairs,real',ext,roots,am,pm,auth,stockRead,lmLang,langs,dm,inputAlphabet,
    stEq,hiEq,capEq,sub,succ,laws⟩ :=
    original_branch_game wood lev oθ tower anchorBound anchorAbove pool parδ clk pad Subtype High Cap
  refine ⟨T,L,K,Tree,νL,θ,Tower,oθ,tower,anchorBound,anchorAbove,low,t,lm,ln,km,read,clock,pad,coded,?_⟩
  unfold Registered
  exact ⟨PP,Raw,F₀,EncName,Names,Var,namedδ,Global,Codes,Free,EL,ER,ML,MR,Mk,Fl,Fr,Bdy,
    Marks,Sats,Bound,Anchor,Largest,Inside,Inacc,Stretch,Atoms,Payload,Lang,Cells,Pairs,Real,
    sy,rf,finite,book,gl,prod,freeLift,dec,nodeReg,sats,ev,anchor,regTests,
    tables,cells,pairs,real',ext,roots,am,pm,auth,stockRead,lmLang,langs,dm,inputAlphabet,
    stEq,hiEq,capEq,sub,succ,
    fun x y hx hy h => laws δ x y clock ((coded x y hx hy).mp h) (.inl (fun _ g => g))⟩

end Arena
end IU13B1.Neeman
