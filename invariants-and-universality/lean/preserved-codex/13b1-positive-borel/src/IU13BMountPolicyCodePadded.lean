import IU13BMountPolicyCodeReadRow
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

variable {C₀ Low Small t₃ t₄ t₅ t₆ t₇ : M.obj}

theorem Extracted.padded (it : Extracted a₀ β g q d i α E t p)
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β) (qw : M.mem q M.omega)
    (gm : M.Map g M.omega (M.app Tower (M.succ β))) :
    ∃ a, NativePaddedDcpPrefix M (M.app Tower β) M.omega M.empty q g a ∧
      Rule5.Scope.Valid M (M.app Tower (M.succ β)) (M.app Tower β) (M.app W α) M.omega M.empty M.one p ∧
      Packs M (M.app Tower β) (M.app W α) p a := by
  have bθ := below_top (below_le a₀.ord bt (at_top _ _))
  have tr := a₀.lev.trans a₀.ord bθ
  have lu := a₀.lev.mono a₀.ord bt (at_top _ _)
  have zero := a₀.lev.ordinals a₀.ord bθ M.empty
    ((ord_mem a₀.ord (below_le a₀.ord bt (at_top _ _))).1 _ db _
      (a₀.inc.1.1.1 _ a₀.inc.2.1 _ M.laws.infinity.1.1))
  have v : Rule5.Scope.Valid M (M.app Tower (M.succ β)) (M.app Tower β) (M.app W α)
      M.omega M.empty M.one p := by
    obtain ⟨X,xl,read⟩ := it.stack
    refine ⟨X,xl,?_⟩
    intro j jw
    obtain ⟨x,xl',sub,rv⟩ := read j jw
    exact ⟨x,xl',sub,(it.same j jw x xl').mp rv⟩
  obtain ⟨a,pk,_⟩ := Rule5.Scope.unpack tr v
  have old j (jw : M.mem j M.omega) :=
    (it.same j jw _ (pk.1.2 _ jw).1).mpr (pk.2 _ jw)
  refine ⟨a,⟨pk.1,?_,?_⟩,v,pk⟩
  · intro j jq
    have jw := M.omega_ord.1 _ qw _ jq
    obtain ⟨small,r⟩ := it.prefixRead j jq
    have eq := value_unique tr (pk.1.2 _ jw).1
      ((Rule5.native_inside_value_iff a₀.ord a₀.lev bt).mp small) (old j jw)
      (fun z zl => r z (lu z zl) ((Rule5.native_inside_value_iff a₀.ord a₀.lev bt).mpr zl))
    exact ⟨_,(gm.2 _ jw).2,eq ▸ (pk.1.2 _ jw).2⟩
  · intro j jw jn
    have eq := value_unique tr (pk.1.2 _ jw).1 zero (old j jw) (it.tail j jw jn)
    exact eq ▸ (pk.1.2 _ jw).2

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
