import IU13BMountPolicyDistinct
import IU13BMountPolicyGrowth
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
variable (a₀ : Nice M Clock H N L Y I Z O raw A typ act start W F ii V f)
variable (τ : Trace M M.omega M.empty M.two Clock N L ii typ raw act start G p)
include a₀ τ

theorem Nice.offer_time (od : M.Ordinal δ) (r : Rising M δ D H N L Y raw A typ)
    (mw : M.mem m M.omega) :
    ∃ b, M.mem b M.omega ∧ ∀ i, M.mem i M.omega → M.mem b i →
      ∃ n, M.mem n M.omega ∧ M.mem m (M.succ n) ∧
        (∀ j, M.mem j (M.succ n) → ∃ a, M.mem a i ∧ M.app ii (M.app G j) = M.app F a) ∧
        (M.atPair A (M.app G (M.succ n)) (M.app F i) →
          M.app V (M.app G (M.succ n)) = i ∧ M.app ii (M.app G (M.succ n)) = M.app F i) := by
  obtain ⟨T,tm,k⟩ := a₀.indices τ
  have distinct := a₀.distinct (T := T) τ od r (fun _ h => (k _ h).2.2.1)
  obtain ⟨b,bw,late⟩ := crossing tm distinct mw
  refine ⟨b,bw,?_⟩
  intro i iw bi
  obtain ⟨t,tw,mt,lo,pr⟩ := late _ iw bi
  obtain ⟨n,nw,rfl⟩ := (M.pred _ tw).resolve_left (fun e => M.laws.empty_spec _ (e ▸ mt))
  refine ⟨n,nw,mt,fun j jn => ⟨_,pr _ jn,(k _ (M.omega_ord.1 _ tw _ jn)).2.2.1⟩,?_⟩
  intro legal
  obtain ⟨eq,mn,app,_⟩ := k _ tw
  have eq' := take_at_crossing a₀.offers iw (tm.2 _ tw).1 mn lo legal
  exact ⟨eq.symm.trans eq',app.trans (congrArg (M.app F) eq')⟩

end Policies
end Arena
end IU13B1.Neeman
