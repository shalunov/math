import IU13BMountPolicyCodeReadClosed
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

theorem identify_support (inc : Inaccessible M δ) (lev : levels M δ W)
    (tr : M.isTrans U) (sm : M.sub (M.app W δ) U)
    (xr : M.mem X (M.app W δ)) (nw : M.mem n M.omega)
    (su : M.mem S U) (sc : Rule5.Scope.Support M U n X S) (c : codes M n X R) :
    S = R := by
  have nr := lev.trans inc.1.1 (at_top _ _) _ (Rule5.rank_omega_mem inc lev) _ nw
  have ru := sm _ (codes_rank inc lev nr xr c)
  apply M.laws.ext
  exact fun x => ⟨fun e => (c x).mpr ((sc _ (tr _ su _ e)).mp e),
    fun e => (sc _ (tr _ ru _ e)).mpr ((c _).mp e)⟩

theorem identify_power (inc : Inaccessible M δ) (lev : levels M δ W)
    (tr : M.isTrans U) (sm : M.sub (M.app W δ) U)
    (xr : M.mem X (M.app W δ)) (su : M.mem S U) (sc : ScopedPower M U X S) :
    S = M.power X := by
  have ru := sm _ (Rule5.rank_power_mem inc lev xr)
  apply M.laws.ext
  exact fun x => ⟨fun e => (M.laws.power_spec _ _).mpr ((sc _ (tr _ su _ e)).mp e),
    fun e => (sc _ (tr _ ru _ e)).mpr ((M.laws.power_spec _ _).mp e)⟩

theorem read_elementary (inc : Inaccessible M δ) (lev : levels M δ W)
    (tr : M.isTrans U) (sm : M.sub (M.app W δ) U)
    (xr : M.mem X (M.app W δ)) (yr : M.mem Y (M.app W δ))
    (ea : ElementaryAt M U M.omega X Y j) : Elementary M X Y j := by
  obtain ⟨jm,inj,all⟩ := ea
  refine ⟨jm,?_,?_⟩
  · intro x y xx yy eq
    exact inj _ xx _ yy _ (jm.2 _ xx).1 (jm.2 _ xx).2 (by rw [eq]; exact (jm.2 _ yy).2)
  intro n nw S R sx ry D E least s t ss rt point
  obtain ⟨S',su,R',ru,P,pu,Q,qu,H,_,sc,rc,sp,rp,c,read⟩ := all _ nw
  have nr := lev.trans inc.1.1 (at_top _ _) _ (Rule5.rank_omega_mem inc lev) _ nw
  have seq := identify_support inc lev tr sm xr nw su sc sx
  have req := identify_support inc lev tr sm yr nw ru rc ry
  subst S' R'
  have peq := identify_power inc lev tr sm (codes_rank inc lev nr xr sx) pu sp
  have qeq := identify_power inc lev tr sm (codes_rank inc lev nr yr ry) qu rp
  subst P Q
  obtain ⟨F,cl,sub⟩ := read_closed sx ry (tr _ (sm _ xr)) (tr _ (sm _ yr)) c
  obtain ⟨dp,eq,hit⟩ := sub _ _ (least _ cl)
  refine read _ dp _ eq _ ss _ rt hit ?_
  have s₀ := (sx _).mp ss
  have t₀ := (ry _).mp rt
  intro i hi
  exact ⟨_,(s₀.2 _ hi).1,_,(t₀.2 _ hi).1,(s₀.2 _ hi).2,(t₀.2 _ hi).2,
    by rw [point _ hi]; exact (jm.2 _ (s₀.2 _ hi).1).2⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
