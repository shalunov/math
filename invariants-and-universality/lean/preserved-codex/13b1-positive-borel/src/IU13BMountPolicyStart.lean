import IU13BMountPolicyBounded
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

open IU13B1.RankClock
def Roots (M : ZFCModel.{0}) (b : GStarAtoms M) (δ : M.obj) :=
  ∀ ζ, M.mem ζ δ → ∃ κ u, M.mem ζ κ ∧ M.mem κ δ ∧ M.mem u b.types ∧
    M.atPair b.domain u κ ∧ M.atPair b.arity u M.two ∧ M.mem u b.elastic ∧
    M.mem u b.root ∧ b.node u M.empty M.empty
variable {K₀ O₀ : M.obj}
variable (q : Scheme M b d₀ Payload Marks rankX Clock I Z O₀ append raw E P T J G K F A f S B g)
include q

theorem Scheme.available (inc : Inaccessible M δ) (lev : levels M δ W)
    (bx : b.X = M.two) (sub : M.sub b.types (M.app W δ)) (xd : M.mem rankX δ)
    (dm : M.Map b.domain b.types δ) (rt : Roots M b δ) :
    Starts M d₀.H d₀.Moves (M.app W δ) d₀.A := by
  refine ⟨q.moves_bounded inc lev sub,?_,fun _ _ _ _ p => (q.key p).2.1⟩
  intro h hh
  obtain ⟨_,_,sm,_,_,pr,_⟩ := q.mount.reads _ hh
  obtain ⟨z,zd,_,t⟩ := native_rule5_above_history_bound inc q.mount.len hh dm sm pr xd xd
  obtain ⟨k,u,zk,kd,ut,d,a,e,r,n⟩ := rt z zd
  have move := q.root_legal bx hh ut a e r n d (t k kd zk).1
  exact ⟨_,(q.key move).2.1,move⟩

end Policies
end Arena
end IU13B1.Neeman
