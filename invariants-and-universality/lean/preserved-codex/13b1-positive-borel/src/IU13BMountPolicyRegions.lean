import IU13BMountCurrentCopyPayoff
import RelayOpenArenaNative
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

/-- Legal moves only. II wins at an I position with no move. At a
stuck II position the point is outside the reachability region. -/
structure Regions (M : ZFCModel.{0}) (P T J G K F A f S B g : M.obj) : Prop where
  ranked : ReachRank M P T M.empty J G K F
  exactG : BackwardClosedPositions M P T M.empty J G
  least : ∀ U, BackwardClosedPositions M P T M.empty J U → M.sub G U
  openDomain : ∀ x, M.mem x A ↔ M.mem x G ∧ M.mem x T
  openMap : M.Map f A G
  openMove : ∀ x, M.mem x A → M.atPair J x (M.app f x) ∧ M.mem (M.app F (M.app f x)) (M.app F x)
  safe : ∀ x, M.mem x S ↔ M.mem x P ∧ ¬M.mem x G
  closedDomain : ∀ x, M.mem x B ↔ M.mem x S ∧ ¬M.mem x T
  closedMap : M.Map g B S
  closedMove : ∀ x, M.mem x B → M.atPair J x (M.app g x)

theorem regions (M : ZFCModel.{0}) (P T J : M.obj) :
    ∃ G K F A f S B g, Regions M P T J G K F A f S B g := by
  obtain ⟨G,K,F,r,c,l⟩ := reach_region_least M P T M.empty J (fun _ h => (M.laws.empty_spec _ h).elim)
  obtain ⟨A,f,a,m,w⟩ := reach_policy r
  obtain ⟨S,s⟩ := M.cut P (M.env G) (fun h => ¬M.mem (h 0) (h 1)) (by sets16410)
  obtain ⟨B,b'⟩ := M.cut S (M.env T) (fun h => ¬M.mem (h 0) (h 1)) (by sets16410)
  obtain ⟨U,u⟩ := M.relate B S (M.env J) (fun h => M.atPair (h 2) (h 0) (h 1)) (by sets16410)
  obtain ⟨g,gm,step⟩ := select u fun x xb => by
    obtain ⟨xs,xt⟩ := (b' x).mp xb
    obtain ⟨xp,xg⟩ := (s x).mp xs
    apply Classical.byContradiction
    intro no
    apply xg
    apply c.2.2 _ xp
    refine .inr ⟨xt,?_⟩
    intro y yp xy
    exact Classical.byContradiction fun yg => no ⟨y,(s _).mpr ⟨yp,yg⟩,xy⟩
  refine ⟨G,K,F,A,f,S,B,g,r,c,l,?_,m,w,s,b',gm,step⟩
  intro x
  exact (a x).trans (and_congr_right fun _ => and_iff_left (M.laws.empty_spec _))

end Policies
end Arena
end IU13B1.Neeman
