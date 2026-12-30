import IU13BMountPolicyCodeReplyFilter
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

variable {η bank : M.obj}

theorem Equipped.read_copy (kw : M.mem k M.omega)
    (gm : M.Map g M.omega (M.app Tower (M.succ α)))
    (test : CopyTest M M.omega Tower a₀.sats e.lang e.payload δ w α g (M.succ k) (M.succ (M.succ k))) :
    Projected e k w α g := by
  obtain ⟨η,args,σ,f,U,S,C,B,lt,dm,pt,st,wl,wp,am,fm,pm,inj,onto,front,order,truth⟩ := test
  obtain ⟨_,tm⟩ := a₀.lev.1
  have p : Perm M (M.succ (M.succ k)) σ := by
    refine ⟨pm,?_,?_⟩
    · intro i j im jm eq
      exact inj i j _ im jm (pm.2 _ im).2 (eq.symm ▸ (pm.2 _ jm).2)
    intro y h
    obtain ⟨i,ih,sy⟩ := onto _ h
    exact ⟨i,ih,map_at pm sy⟩
  refine ⟨η,args,σ,f,(M.mem_succ _ _).mpr lt,dm,?_⟩
  rw [map_at tm pt,map_at a₀.satMap st,map_at e.lm wl,map_at e.pm wp]
  have sw := M.laws.infinity.1.2 _ kw
  refine ⟨am,fm,p,?_,?_,truth⟩
  · intro i iq
    exact map_at am (front _ _ iq (gm.2 _ (M.omega_ord.1 _ sw _ iq)).2)
  intro i h
  exact map_at fm (order _ _ _ h (p.1.2 _ h).2 (am.2 _ (p.1.2 _ h).1).2)

theorem Equipped.repeat_at (ad : M.mem α θ) (da : M.mem δ α)
    (st : M.mem (M.succ α) (M.succ θ))
    (kw : M.mem k M.omega) (ut : M.mem u e.atoms.types)
    (ar : M.atPair e.atoms.arity u (M.succ (M.succ k)))
    (gm : M.Map g M.omega (M.app Tower (M.succ α)))
    (truth : typeTruth M (M.app e.lang u) (M.app a₀.sats (M.succ α)) g (M.app e.payload u))
    (repeatable : Repeats M M.omega Tower a₀.sats e.lang e.payload δ θ e.atoms.arity w u) :
    Projected e k w α g := by
  obtain ⟨_,tm⟩ := a₀.lev.1
  exact e.read_copy kw gm (repeatable _ _ _ _ _ _ _ _ _ _ kw rfl rfl ar ad da rfl
    (tm.2 _ st).2 (a₀.satMap.2 _ st).2 (e.lm.2 _ ut).2 (e.pm.2 _ ut).2 gm truth)

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
