import IU13BMountPolicyCodeBridgeShort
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

theorem lift_projection
    (inc : Inaccessible M δ) (lev : levels M δ W) (tr : M.isTrans U) (su : M.sub (M.app W δ) U)
    (ad : M.mem α δ)
    (test : Rule5.Scope.Projected M U M.omega M.empty M.one M.two d α E (M.app W α) x C B) :
    ∃ P T c j, ShortMap M U δ W d α E P T c j ∧ M.mem x (M.power (M.app W α)) ∧
      M.sub B C ∧ ∀ q, M.mem q C → (M.mem q B ↔ M.mem q (M.app j x)) := by
  obtain ⟨A,au,P,pu,T,_,c,_,short,emb,xa,projection⟩ := test
  obtain ⟨eq,j,map⟩ := bridge_short inc lev tr su ad au pu short emb
  subst A
  obtain ⟨f,fu,a,au,p,pp,eq,constant,y,yu,out,bc,read⟩ := projection
  have yt := (pair_domain map.table.2.2.1.2.1 out).2
  have hit := (map.constants _ xa _ yt).mpr ⟨f,fu,a,au,p,pp,eq,constant,out⟩
  rw [←map_at map.elementary.1 hit] at read
  exact ⟨P,T,c,j,map,xa,bc,read⟩

theorem two_label (tr : M.isTrans U) (om : M.mem M.omega U) (tw : M.mem a M.omega)
    (edge : Rule5.ScopedNext M U M.one a) : a = M.two := by
  have au := tr _ om _ tw
  have tu := tr _ om _ (M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1))
  apply M.laws.ext
  intro i
  exact ⟨fun h => (M.mem_succ _ _).mpr ((edge _ (tr _ au _ h)).mp h),
    fun h => (edge _ (tr _ tu _ h)).mpr ((M.mem_succ _ _).mp h)⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
