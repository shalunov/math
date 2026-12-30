import IU13BMountPolicyCodeTransferRanks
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

theorem Equipped.exceeds_cut
    (xt : M.mem x e.atoms.types) (wt : M.mem w e.atoms.types)
    (xa : M.atPair e.atoms.arity x (M.succ k)) (wa : M.atPair e.atoms.arity w (M.succ (M.succ k)))
    (xd : M.atPair e.atoms.domain x d) (wd : M.atPair e.atoms.domain w τ) (dt : M.mem d τ)
    (kw : M.mem k M.omega) (vm : M.Map X k Γ)
    (gap : M.mem (M.succ (triple M νL)) νH) (ht : M.mem (M.succ νH) (M.succ θ))
    (gm : M.Map g M.omega (M.app Tower (M.succ νH))) (gt : NativeRule6Tuple M Tree X k νH g)
    (gx : typeTruth M (M.app e.lang x) (M.app a₀.sats (M.succ νH)) g (M.app e.payload x))
    (hm : M.Map h M.omega (M.app Tower (triple M νL))) (hs : NativeRule6Tuple M Tree X k νL h)
    (hw : typeTruth M (M.app e.lang w) (M.app a₀.sats (triple M νL)) h (M.app e.payload w)) :
    M.atPair e.atoms.exceeds w x := by
  have vo := ordinal_le a₀.ord ht
  have lt := vo.1 _ (below_top gap) _ (at_top _ _)
  have b := below_top (below_le a₀.ord ht lt)
  obtain ⟨Y,ym,ya,yr⟩ := e.row xt xa ht gm gx
  obtain ⟨Z,zm,za,zr⟩ := e.row wt wa b hm hw
  have same (i) (hi : M.mem i (M.succ k)) : M.app Y i = M.app Z i := by
    rw [ya _ hi,za _ (below_top hi)]
    rcases M.pred _ (M.omega_ord.1 _ (M.laws.infinity.1.2 _ kw) _ hi) with rfl|⟨j,_,rfl⟩
    · exact (map_at gm gt.1).trans (map_at hm hs.1).symm
    have jk := below_le (ord_mem M.omega_ord kw) hi (at_top _ _)
    have val := (vm.2 _ jk).2
    exact (map_at gm (gt.2.1 _ _ jk val)).trans (map_at hm (hs.2.1 _ _ jk val)).symm
  have low : M.Map Y (M.succ k) (M.app Tower (triple M νL)) :=
    ⟨ym.1,fun i hi => ⟨by rw [same _ hi]; exact (zm.2 _ (below_top hi)).1,(ym.2 _ hi).2⟩⟩
  let R := M.succ (M.succ k)
  obtain ⟨P,rp⟩ := M.relate R R (M.env R) (fun s => s 1 = s 0) (by sets16410)
  change M.Rel R R P (fun i j => j = i) at rp
  obtain ⟨pm,_⟩ := rp.map (fun _ hi => ⟨_,hi,rfl,fun _ _ e => e⟩)
  have hit i (hi : M.mem i R) := (rp.2 _ _ hi hi).mpr rfl
  obtain ⟨_,tm⟩ := a₀.lev.1
  apply (e.ext.2 _ _ wt xt).mpr
  refine ⟨_,_,_,_,_,_,_,Z,Y,Z,P,wa,xa,fun _ i => below_top i,wd,xd,dt,
    ordinal_le a₀.ord b,vo,⟨_,rfl,below_top gap⟩,(tm.2 _ b).2,zm,low,zm,pm,?_,
    fun _ hi => ⟨_,hi,hit _ hi⟩,?_,fun _ hi => ⟨_,_,hit _ hi,(zm.2 _ hi).2,(zm.2 _ hi).2⟩,
    ⟨_,rfl,yr⟩,⟨_,rfl,zr⟩⟩
  · intro i j z ip jp iz jz
    exact ((rp.2 _ _ ip (pair_domain pm iz).2).mp iz).symm.trans
      ((rp.2 _ _ jp (pair_domain pm jz).2).mp jz)
  intro i hi
  exact ⟨_,(ym.2 _ hi).2,by rw [same _ hi]; exact (zm.2 _ (below_top hi)).2⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
