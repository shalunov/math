import IU13BMountPolicyCodeShortBound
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

open Rule5.Scope
variable {PS PR B' D' : M.obj}

/-- Actual elementary constant map and the exact scoped extender tables
from which it was recovered. The carrier of the source is V_(α+1). -/
structure ShortMap (M : ZFCModel.{0}) (U δ W d α E P T c j : M.obj) : Prop where
  table : ExactShort M U M.omega M.empty M.one M.two d α E (M.app W α)
    (M.power (M.app W α)) P T c
  short : M.mem P (M.app W δ)
  target : M.mem T (M.app W δ)
  collapse : M.mem c (M.app W δ)
  graph : M.mem j (M.app W δ)
  transitive : M.isTrans T
  elementary : Elementary M (M.power (M.app W α)) T j
  constants : ∀ x, M.mem x (M.power (M.app W α)) →
    ∀ y, M.mem y T → (M.atPair j x y ↔ ConstantValue M U d P c x y)
  fixed : ∀ b, M.mem b d → M.app j b = b
  critical : M.mem d (M.app j d)
  strength : M.sub (M.app W α) T
  exactStrength : ∃ z, M.mem z (M.power (M.app W α)) ∧ ¬ M.mem z T

theorem bridge_short
    (inc : Inaccessible M δ) (lev : levels M δ W) (tr : M.isTrans U) (su : M.sub (M.app W δ) U)
    (ad : M.mem α δ) (au : M.mem A U) (pu : M.mem P U)
    (table : ExactShort M U M.omega M.empty M.one M.two d α E (M.app W α) A P T c)
    (emb : ShortEmbedding M U M.omega d A T P c) :
    A = M.power (M.app W α) ∧ ∃ j, ShortMap M U δ W d α E P T c j := by
  have vr := (lev.2 _ (at_top _ _) (M.app W α)).mpr ⟨α,ad,fun _ h => h⟩
  have eq := identify_power inc lev tr su vr au table.1
  subst A
  have ar := Rule5.rank_power_mem inc lev vr
  have keep := table
  obtain ⟨_,da,col,fixed,⟨m,mt,mv,dm⟩,str,exactStr,_⟩ := table
  obtain ⟨pr,yr,tt,cr⟩ := collapse_small inc lev tr da ad ar pu col
  obtain ⟨j,_,ea,con⟩ := emb
  have elem := read_elementary inc lev tr su ar yr ea
  have jr := Rule5.rank_map_mem inc lev ar yr elem.1
  have ord := lev.ordinals inc.1.1 (below_top ad)
  have vt := lev.trans inc.1.1 (below_top ad)
  have weak (x) (xa : M.mem x α) := (M.laws.power_spec _ _).mpr (vt _ (ord x xa))
  refine ⟨rfl,j,keep,pr,yr,cr,jr,tt,elem,con,?_,?_,str,exactStr⟩
  · intro b bd
    have ba := (ord_mem inc.1.1 ad).1 _ da _ bd
    exact map_at elem.1 ((con _ (weak b ba) _ (str _ (ord b ba))).mpr (fixed _ bd))
  rw [map_at elem.1 ((con _ (weak d da) _ mt).mpr mv)]
  exact dm

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
