import IU13BMountPolicyCodeTwins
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

theorem Equipped.double (agree : AgreesAt M Worlds Γ a₀.codes Tower a₀.sats νL νH)
    (present : M.mem Tree Worlds) (kw : M.mem k M.omega) (vm : M.Map X k Γ)
    (row : Realized M M.empty M.omega Tower a₀.sats e.lang e.payload Tree k X u νL) :
    Realized M M.empty M.omega Tower a₀.sats e.lang e.payload Tree k X u νH := by
  obtain ⟨_,U,Sat,C,B,g,rfl,t,s,l,p,gm,slot,truth⟩ := row
  have same := agree Tree k X C B present kw vm
    ((M.laws.power_spec _ _).mp (pair_domain e.lm l).2)
    ((M.laws.power_spec _ _).mp (pair_domain e.pm p).2)
  obtain ⟨η,U',S',f,rfl,r,w,fm,new,actual⟩ :=
    same.mp ⟨_,_,_,g,rfl,t,s,gm,slot,truth⟩
  exact ⟨_,_,_,_,_,f,rfl,r,w,l,p,fm,new,actual⟩

theorem Equipped.short_type (wood : Woodin M δ)
    (ut : M.mem u e.atoms.types) (ud : M.atPair e.atoms.domain u d)
    (ua : M.atPair e.atoms.arity u (M.succ (M.succ k))) (kw : M.mem k M.omega)
    (truth : typeTruth M (M.app e.lang u) Sat g (M.app e.payload u)) :
    ∃ x, M.mem x e.atoms.types ∧ M.atPair e.atoms.domain x d ∧
      M.atPair e.atoms.arity x (M.succ k) ∧ x = Rule5.token M d k (M.app e.payload x) ∧
      (∀ p, M.mem p (M.app e.payload x) ↔ M.mem p (M.app e.payload u) ∧
        Rule5FreeInPrefix M a₀.free p (M.succ k)) ∧
      typeTruth M (M.app e.lang x) Sat g (M.app e.payload x) := by
  obtain ⟨x,xt,xd,xa,eq,row⟩ := e.at_domain wood (pair_domain e.dm ud).2 kw Sat g
  refine ⟨x,xt,xd,xa,eq,?_,row⟩
  intro p
  rw [row p,truth p,e.langs _ _ _ xt xd xa p,e.langs _ _ _ ut ud ua p]
  exact ⟨fun ⟨⟨c,f⟩,s⟩ => ⟨⟨⟨c,fun _ h => below_top (f _ h)⟩,s⟩,f⟩,
    fun ⟨⟨⟨c,_⟩,s⟩,f⟩ => ⟨⟨c,f⟩,s⟩⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
