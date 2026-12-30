import IU13BMountPolicyDomains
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

structure Rising (M : ZFCModel.{0}) (δ D H N L Y raw A typ : M.obj) : Prop where
  doms : M.Map D Y δ
  higher : ∀ h y x h' y', M.mem h N → M.mem y Y → M.atPair A h y →
    M.mem x M.two → M.mem h' H → M.mem y' Y → M.atPair A h' y' →
    M.atPair raw (M.ordered (M.app typ (M.ordered h y)) x) h' → M.app L h' ≠ M.empty →
    M.mem (M.app D y) (M.app D y')
variable {K₀ O₀ : M.obj}
variable (q : Scheme M b d₀ Payload Marks rankX Clock I Z O₀ append raw E P T J G K F A f S B g)
include q

theorem Scheme.rising (bx : b.X = M.two) (d : Measure M b d₀.Moves δ D)
    (st : Stable M Clock d₀.H N d₀.Length d₀.Moves I Z O₀ raw d₀.A typ act start)
    (ans : Answers M b d₀ N typ) :
    Rising M δ D d₀.H N d₀.Length d₀.Moves raw d₀.A typ := by
  refine ⟨d.tab,?_⟩
  intro h y x h' y' hn yy move xb _ _ second edge pos
  have lt := q.larger_domain d second pos
  obtain ⟨r,eq,_,prev,_⟩ := q.recorded st ans hn move (bx.symm ▸ xb)
  rw [map_at q.data.action edge] at prev
  rw [eq] at yy ⊢
  rw [d.read _ _ _ yy,←prev]
  exact lt

end Policies
end Arena
end IU13B1.Neeman
