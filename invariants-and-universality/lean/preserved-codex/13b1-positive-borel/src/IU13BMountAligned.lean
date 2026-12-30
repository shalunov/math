import IU13BMountAtRoot
import IU13BNativeRule5MountGame
import IU13BNativeRule5MountClock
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
open IU13B1.RankClock IU13B1.NativeGstar.Rule5Mount
variable {b : GStarAtoms M} {book : Book M}
variable {Clock K Tree θ Tower νL Pool Par Subtype High Cap : M.obj}
variable {Sats Codes Free Largest Inside Inacc Stretch Payload Marks Raw Names
  PP Var EncName namedδ rankX hist β k s mark τ u ζ : M.obj}

set_option maxRecDepth 16000
set_option maxHeartbeats 50000000
def AlignedPlay (V : ZFCModel.{0}) (δ κ W π C Par Subtype High Cap : V.obj)
    (Pay : V.obj → V.obj → Prop) :=
  ∃ T νL θ Tower Clock L K Tree, PackedGameTree V π C T ∧
    (∀ x y, real V x → real V y → (Pay x y ↔ PackedGameBranch V κ T x y)) ∧
    V.Cofinality θ θ ∧ levels V θ Tower ∧ V.mem (V.succ νL) (V.succ θ) ∧
    V.mem δ νL ∧ V.mem Tree (V.app Tower νL) ∧
    IU13B1.NativeGstar.GStarBinaryClock V Clock ∧ V.Rel T V.omega L (PackedLength V) ∧
    V.Map L T V.omega ∧ V.Map K T V.omega ∧
    (∀ v, V.mem v T → V.app K v = V.app Clock (V.app L v)) ∧
    (∀ p, V.mem p Tree ↔ VacuousNode V T K p) ∧
  ∃ PP Raw F EncName Names Var namedδ Global Codes Free EL ER ML MR Mk Fl Bdy
    Marks Sats Largest Inside Inacc Stretch,
  ∃ Atoms : GStarAtoms V, ∃ Payload Lang Cells Pairs Real,
    Rule5.Scope.NodeRegistration V T Clock Codes Marks Raw F EL ER ML MR Mk Var Global Fl Bdy EncName ∧
    V.Product V.omega (V.app Tower θ) Cells ∧ V.Product (V.succ θ) (V.power Cells) Pairs ∧
    V.Rel Atoms.types Pairs Real
      (NativeRule6RankRealized V V.omega Tower Atoms.arity Lang Payload Sats) ∧
    V.Rel Atoms.types Atoms.types Atoms.exceeds
      (NativeActualRankExceeds V Atoms.arity Atoms.domain Tower Real) ∧
    (∀ u, V.mem u Atoms.root ↔ V.mem u Atoms.types ∧
      Rule5.RootRealized V V.omega V.empty V.one V.two Tree νL Tower Sats Lang Atoms.arity Payload u) ∧
    (∀ v a b, Atoms.node v a b ↔ IU13B1.NativeGstar.ActualPayloadNode V Payload Marks v a b) ∧
    V.Map Atoms.domain Atoms.types δ ∧ Atoms.X = V.two ∧
    Atoms.subtype = Subtype ∧ Atoms.high = High ∧ Atoms.cap = Cap ∧
    ∀ rankX, V.mem rankX δ →
      ∃ d J Z Kraw append raw, Mounted V Atoms Payload Marks rankX d ∧
        RawTables V Atoms d J Z Kraw append raw ∧
      ∀ x y, real V x → real V y → Pay x y →
        AtRoot V Atoms d δ W θ Tower PP Par Var EncName namedδ Tree νL ∧
        Move V Atoms d δ W θ Tower Tree T Clock K Sats x y Codes Free Largest Inside Inacc Stretch Payload
          Marks Real Raw Names F PP Par Var EncName namedδ rankX

theorem aligned_game {Pay : M.obj → M.obj → Prop}
    (wood : Woodin M δ) (lev : levels M δ W) (parδ : M.mem Par (M.app W δ))
    (Subtype High Cap : M.obj) (ok : M.Ordinal κ) (dk : M.mem δ κ)
    (ty : OrdinalGameTree M F d κ C) (grid : Grid M π)
    (sign : ∀ x y, real M x → real M y → (GameTreeProjects M π κ C x y ↔ Pay x y)) :
    AlignedPlay M δ κ W π C Par Subtype High Cap Pay := by
  obtain ⟨T,t⟩ := exists_packedGameTree M π C
  obtain ⟨νL,θ,Tower,cf,tower,bound,dv,pad⟩ := all_padding wood.1.1.1 T
  obtain ⟨Clock,L,K,Tree,clk,lr,lm,km,clock,padded⟩ := packed_clock_and_tree t
  have dt := cf.1.1.1 _ (below_le cf.1.1 bound (at_top _ _)) _ dv
  have pt := pad K Tree padded
  have coded x y (hx : real M x) (hy : real M y) : Pay x y ↔ PackedGameBranch M κ T x y :=
    (sign x y hx hy).symm.trans (packedGameBranch_iff grid t).symm
  obtain ⟨PP,Raw,F₀,EncName,Names,Var,namedδ,Global,Codes,Free,EL,ER,ML,MR,Mk,Fl,Fr,Bdy,
    Marks,Sats,Bound,SAnchor,Largest,Inside,Inacc,Stretch,B,Payload,Lang,Cells,Pairs,Real,
    sy,rf,finite,reg,gl,prod,freeLift,dec,nodeReg,sats,eval,anchor,regTests,tables,cells,pairs,real,
    ext,roots,am,pm,auth,stockRead,lmLang,langs,dm,inputAlphabet,stEq,hiEq,capEq,sub,succ,laws⟩ :=
    Rule5.original_phase_A_game wood lev cf.1.1 tower bound dv (Pool:=M.app W δ)
      (fun _ a => a) parδ clk padded Subtype High Cap
  refine ⟨T,νL,θ,Tower,Clock,L,K,Tree,t,coded,cf,tower,bound,dv,pt,clk,lr,lm,km,clock,padded,
    PP,Raw,F₀,EncName,Names,Var,namedδ,Global,Codes,Free,EL,ER,ML,MR,Mk,Fl,Bdy,
    Marks,Sats,Largest,Inside,Inacc,Stretch,B,Payload,Lang,Cells,Pairs,Real,
    nodeReg,cells,pairs,real,ext,roots,auth,dm,inputAlphabet,stEq,hiEq,capEq,?_⟩
  intro rankX xd
  obtain ⟨d₁,J,Z,Kraw,append,raw,m,tabs,branches⟩ := laws rankX xd
  refine ⟨d₁,J,Z,Kraw,append,raw,m,tabs,?_⟩
  intro x y hx hy pay
  obtain ⟨root,move⟩ := branches κ x y F d C π L ok dk ty t ((coded x y hx hy).mp pay) lr lm km clock
  exact ⟨from_root wood lev cf dt pt m root,move⟩
end Arena
end IU13B1.Neeman
