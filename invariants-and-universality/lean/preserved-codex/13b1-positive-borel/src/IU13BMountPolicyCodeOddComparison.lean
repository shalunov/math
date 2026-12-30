import IU13BMountPolicyCodeCutExceeds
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
variable {a₀ : Materials M δ W θ Tower νL Pool Par}

variable (e : Equipped a₀ Tree Subtype High Cap)

variable {Worlds νH τ ξ ψ : M.obj}

def ElasticAt (e : Equipped a₀ Tree Subtype High Cap) (x : M.obj) :=
  Rule5ElasticToken M e.payload e.atoms.arity a₀.largest a₀.inside a₀.inacc a₀.stretch x

theorem Equipped.elastic_short (ut : M.mem u e.atoms.types) (el : M.mem u e.atoms.elastic)
    (kw : M.mem k M.omega) (ua : M.atPair e.atoms.arity u (M.succ (M.succ k)))
    (truth : typeTruth M (M.app e.lang u) Sat g (M.app e.payload u))
    (xt : M.mem x e.atoms.types) (xa : M.atPair e.atoms.arity x (M.succ k))
    (cut : ∀ p, M.mem p (M.app e.payload x) ↔ M.mem p (M.app e.payload u) ∧
        Rule5FreeInPrefix M a₀.free p (M.succ k)) :
    ElasticAt e x := by
  obtain ⟨⟨p,a,pc,pf,pt⟩,⟨i,b,ic,fi,it⟩,⟨r,c,rc,fr,rt⟩,⟨s,d,sc,fs,st⟩⟩ :=
    (rule5_selected_elastic_iff e.dcp e.ar ut (M.laws.infinity.1.2 _ kw) ua truth).mp el
  exact ⟨_,_,p,i,r,s,(e.pm.2 _ xt).2,xa,a,(cut _).mpr ⟨(truth _).mpr ⟨pc,pt⟩,pf⟩,
    b,(cut _).mpr ⟨(truth _).mpr ⟨ic,it⟩,fi⟩,c,(cut _).mpr ⟨(truth _).mpr ⟨rc,rt⟩,fr⟩,
    d,(cut _).mpr ⟨(truth _).mpr ⟨sc,st⟩,fs⟩⟩

structure OddComparison (e : Equipped a₀ Tree Subtype High Cap)
    (νH k X s t u d x τ w g h : M.obj) : Prop where
  shortMem : M.mem x e.atoms.types
  shortDom : M.atPair e.atoms.domain x d
  shortArity : M.atPair e.atoms.arity x (M.succ k)
  shortToken : x = Rule5.token M d k (M.app e.payload x)
  cut : ∀ p, M.mem p (M.app e.payload x) ↔ M.mem p (M.app e.payload u) ∧
        Rule5FreeInPrefix M a₀.free p (M.succ k)
  shortElastic : ElasticAt e x
  upperMap : M.Map g M.omega (M.app Tower (M.succ νH))
  upperTuple : NativeRule6Tuple M Tree X k νH g
  upperTruth : typeTruth M (M.app e.lang u) (M.app a₀.sats (M.succ νH)) g (M.app e.payload u)
  shortTruth : typeTruth M (M.app e.lang x) (M.app a₀.sats (M.succ νH)) g (M.app e.payload x)
  jump : M.mem d τ
  small : M.mem τ δ
  inc : Inaccessible M τ
  ready : M.mem w e.atoms.types
  dom : M.atPair e.atoms.domain w τ
  arity : M.atPair e.atoms.arity w (M.succ (M.succ k))
  issued : w = Rule5.token M τ (M.succ k) (M.app e.payload w)
  elastic : ElasticAt e w
  lowerMap : M.Map h M.omega (M.app Tower (triple M νL))
  lowerTuple : NativeRule6Tuple M Tree X k νL h
  lowerTruth : typeTruth M (M.app e.lang w) (M.app a₀.sats (triple M νL)) h (M.app e.payload w)
  high : M.atPair e.atoms.high w (M.succ k)
  cap : M.atPair e.atoms.cap w (M.succ k)
  root : e.atoms.node w M.empty M.empty
  current : e.atoms.node w s t
  exceeds : M.atPair e.atoms.exceeds w x

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
