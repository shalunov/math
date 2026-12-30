import IU13BMountPolicyCodeGatePolicy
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

include a₀
theorem Materials.identify_low
    (bt : M.mem (M.succ β) (M.succ θ)) (uL : M.mem L (M.app Tower (M.succ β)))
    (vu : M.mem νH (M.app Tower (M.succ β)))
    (lower : LowerUniverse M (M.app Tower (M.succ β)) L νH) :
    νH = β ∧ L = M.app Tower β := by
  have std := actual_lower_universe a₀.ord a₀.lev bt
  have tr := a₀.lev.trans a₀.ord bt
  constructor
  · rcases std.2.2 _ vu lower.2.1 with h|h
    · exact h
    exact (lower.1.2.2 ((lower.1.1 _ vu).mpr ((std.1.1 _ vu).mp (std.1.2.1 _ vu h)))).elim
  apply M.laws.ext
  intro x
  have sub := a₀.lev.mono a₀.ord bt (at_top _ _)
  exact ⟨fun h => (std.1.1 _ (tr _ uL _ h)).mpr ((lower.1.1 _ (tr _ uL _ h)).mp h),
    fun h => (lower.1.1 _ (sub _ h)).mpr ((std.1.1 _ (sub _ h)).mp h)⟩

theorem Materials.identify_small
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β)
    (ad : M.mem α δ) (r : ScopedRank M (M.app Tower (M.succ β)) α X) :
    X = M.app W α := by
  obtain ⟨H,_,test,x⟩ := r
  have tr := a₀.lev.trans a₀.ord bt
  have inc : M.sub (M.app W δ) (M.app Tower (M.succ β)) := by
    rw [← a₀.lev.agree a₀.stages a₀.ord (below_top (below_le a₀.ord bt (below_top db))) (at_top _ _)]
    exact a₀.lev.mono a₀.ord bt (below_top db)
  have lim := Rule5.inaccessible_no_last_rank a₀.inc
  have fd : M.mem (Rule5.nativeRankFour M α) δ := lim _ (lim _ (lim _ (lim _ ad)))
  have small := fun y hy => inc _ (a₀.stages.mono a₀.inc.1.1 (at_top _ _) fd y hy)
  obtain ⟨R,r,_,au,_,yu,rm,eq⟩ :=
    Rule5.native_small_actual_rank_witness a₀.inc.1.1 a₀.stages (below_top fd) small
  have id := Rule5.native_scoped_levels_identifies tr au (ord_mem a₀.inc.1.1 ad) r rm yu test _ (at_top _ _)
  obtain ⟨_,_,_,_,_,hm,_⟩ := test
  exact (map_at hm x).symm.trans (id.trans eq)

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
