import IU13BMountPolicyCodeTrueStrength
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

def Tested (a₀ : Materials M δ W θ Tower νL Pool Par) (β q d i α E p : M.obj) :=
  CanonicalAt M (M.app Tower (M.succ β)) (M.app Tower β) M.omega Par a₀.var β i q p d α E
    (M.power a₀.PP) (Rule5.Frame.child M) (Rule5.Frame.masks M) a₀.enc a₀.main δ
    (M.app W α) M.empty M.one

structure Extracted (a₀ : Materials M δ W θ Tower νL Pool Par) (β g q d i α E t p : M.obj) : Prop where
  id : M.mem i δ
  above : M.mem i α
  critical : M.mem d α
  inside : M.mem α δ
  inaccessible : Inaccessible M α
  carrier : M.mem E (M.app W δ)
  pack : M.mem t (M.app Tower β)
  stack : Valid M (M.app Tower (M.succ β)) (M.app Tower β) (M.app W M.omega) M.omega M.empty M.one t
  prefixRead : ∀ j, M.mem j q →
    Retained M (M.app Tower (M.succ β)) (M.app W M.omega) M.empty M.one t j (M.app g j)
  tail : ∀ j, M.mem j M.omega → ¬ M.mem j q →
    ReadValue M (M.app Tower β) (M.app W M.omega) M.empty M.one t j M.empty
  target : M.mem p (M.app Tower β)
  same : SamePackedStack M (M.app Tower (M.succ β)) (M.app Tower β) M.omega M.empty M.one
    (M.app W M.omega) t (M.app W α) p
  examined : Tested a₀ β q d i α E p

theorem MovesAt.extract (moves : MovesAt a₀ β d q g)
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β) (id : M.mem i δ) :
    ∃ α E t p, Extracted a₀ β g q d i α E t p := by
  obtain ⟨t,_,kept,L,lu,ν,vu,lower,tl,valid,pad,all⟩ := moves
  obtain ⟨eβ,eL⟩ := Materials.identify_low (a₀ := a₀) bt lu vu lower
  subst ν L
  obtain ⟨α,_,E,_,Small,_,p,pl,ia,ad,inside,rank,same,test⟩ := all i id
  have a := test
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,da,_,_,stock,_⟩ := a
  have eq := Materials.identify_small (a₀ := a₀) bt db ad stock
  subst Small
  have inc : M.sub (M.app W δ) (M.app Tower (M.succ β)) := by
    rw [← a₀.lev.agree a₀.stages a₀.ord (below_top (below_le a₀.ord bt (below_top db))) (at_top _ _)]
    exact a₀.lev.mono a₀.ord bt (below_top db)
  have ina := actual_inaccessible a₀.inc a₀.stages (a₀.lev.trans a₀.ord bt) inc ad rank
  have ed := (Rule5.native_scoped_delta_inside_moving_rank a₀.ord a₀.lev bt db a₀.inc a₀.stages).mp inside
  exact ⟨α,E,t,p,id,ia,da,ad,ina,ed,tl,valid,kept,pad,pl,same,test⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
