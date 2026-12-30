import IU13BMountPolicyCodeStock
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
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

open IU13B1.RankClock IU13B1.RankClock.Rule5.Frame IU13B1.RankClock.Rule5.Frame.Uniform
namespace NodeCode
variable {Prod Raw Idx Window Free Nm Var Global q α β key : M.obj}

open Rule5.HistoryMark Rule5.Scope
variable {EncName Pool Names namedδ Par Codes FF EL ER ML MR Mk Fl Fr Bdy Sats Tower θ Sat mark : M.obj}

variable {νL : M.obj}

variable {Tree Subtype High Cap : M.obj}
variable (a₀ : Materials M δ W θ Tower νL Pool Par)

structure Equipped (a₀ : Materials M δ W θ Tower νL Pool Par) (Tree Subtype High Cap : M.obj) where
  atoms : GStarAtoms M
  payload : M.obj
  lang : M.obj
  cells : M.obj
  pairs : M.obj
  realTable : M.obj
  dcp : Rule5DcpTables M atoms.types δ a₀.codes atoms.domain atoms.arity payload a₀.free
    a₀.largest a₀.inside a₀.inacc a₀.stretch atoms.elastic
  cellProd : M.Product M.omega (M.app Tower θ) cells
  pairProd : M.Product (M.succ θ) (M.power cells) pairs
  real : M.Rel atoms.types pairs realTable
    (NativeRule6RankRealized M M.omega Tower atoms.arity lang payload a₀.sats)
  ext : M.Rel atoms.types atoms.types atoms.exceeds
    (NativeActualRankExceeds M atoms.arity atoms.domain Tower realTable)
  root : ∀ u, M.mem u atoms.root ↔ M.mem u atoms.types ∧
    Rule5.RootRealized M M.omega M.empty M.one M.two Tree νL Tower a₀.sats lang atoms.arity payload u
  ar : M.Map atoms.arity atoms.types M.omega
  pm : M.Map payload atoms.types (M.power a₀.codes)
  auth : ∀ u s t, atoms.node u s t ↔ ActualPayloadNode M payload a₀.marks u s t
  tokens : ∀ d a b, M.mem d δ → M.mem a M.omega → M.sub b a₀.codes →
    M.mem (Rule5.token M d a b) (M.app W δ) →
      M.mem (Rule5.token M d a b) atoms.types ∧ M.atPair atoms.domain (Rule5.token M d a b) d ∧
      M.atPair atoms.arity (Rule5.token M d a b) (M.succ a) ∧ M.atPair payload (Rule5.token M d a b) b
  lm : M.Map lang atoms.types (M.power a₀.codes)
  langs : ∀ u d a, M.mem u atoms.types → M.atPair atoms.domain u d → M.atPair atoms.arity u a →
    ∀ p, M.mem p (M.app lang u) ↔
      (M.mem p a₀.codes ∧ Rule5.ordinaryFrozenLanguagePair M (M.app W d) d p) ∧ Rule5FreeInPrefix M a₀.free p a
  dm : M.Map atoms.domain atoms.types δ
  bx : atoms.X = M.two
  st : atoms.subtype = Subtype
  hi : atoms.high = High
  cap : atoms.cap = Cap
  sub : M.sub atoms.types (M.app W δ)
  arity : ∀ u, M.mem u atoms.types → ∃ q, M.mem q M.omega ∧ M.atPair atoms.arity u (M.succ q)

theorem Materials.equip (Tree Subtype High Cap : M.obj) : Nonempty (Equipped a₀ Tree Subtype High Cap) := by
  obtain ⟨b,P,L,C,D,A,tables,cp,dp,re,ex,rt,ar,pm,auth,tok,lm,langs,dm,bx,st,hi,cap,sub,w⟩ :=
    Rule5.original_gstar_registry a₀.stages Tower a₀.sats Tree νL (M.succ θ) (M.app Tower θ)
      a₀.codes a₀.free a₀.largest a₀.inside a₀.inacc a₀.stretch a₀.marks Subtype High Cap
  exact ⟨⟨Rule5Mount.native b,P,L,C,D,A,tables,cp,dp,re,ex,rt,ar,pm,auth,tok,lm,langs,dm,bx,st,hi,cap,sub,w⟩⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
