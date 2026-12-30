import IU13BMountPolicyStrict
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

theorem Nice.distinct (od : M.Ordinal δ) (r : Rising M δ D H N L Y raw A typ)
    (atT : ∀ i, M.mem i M.omega → M.app ii (M.app G i) = M.app F (M.app T i)) :
    M.InjOn T M.omega := by
  have hh (i) (iw : M.mem i M.omega) := a₀.policy.inside _ (τ.1.2 _ iw).1
  have gm : M.Map G M.omega H :=
    ⟨τ.1.1,fun _ iw => ⟨hh _ iw,(τ.1.2 _ iw).2⟩⟩
  obtain ⟨R,rm,a⟩ := gstar_history_track gm a₀.responses
  obtain ⟨U,um,t⟩ := gstar_history_track rm r.doms
  have inj : M.InjOn U M.omega := by
    apply injective_of_rise od um
    intro i iw
    have sw := M.laws.infinity.1.2 _ iw
    rw [t _ iw,t _ sw,a _ iw,a _ sw]
    refine r.higher _ _ (M.app p i) _ _ (τ.1.2 _ iw).1 (a₀.responses.2 _ (hh _ iw)).1
      (a₀.first _ (hh _ iw)).2.2 (τ.2.1.2 _ iw).1 (hh _ sw) (a₀.responses.2 _ (hh _ sw)).1
      (a₀.first _ (hh _ sw)).2.2 ?_ ?_
    · have pm := (a₀.policy.atPost a₀.responses (hh _ iw)).1
      have cell := (a₀.policy.inputs _).mpr ⟨_,_,pm,(τ.2.1.2 _ iw).1,rfl⟩
      rw [(a₀.policy.eval a₀.responses τ iw).2.1]
      exact (a₀.policy.advance.2 _ cell).2
    rw [(a₀.policy.eval a₀.responses τ sw).1]
    exact fun e => M.laws.empty_spec _ (e ▸ (show M.mem i (M.succ i) from at_top _ _))
  intro i j iw jw eq
  apply inj _ _ iw jw
  rw [t _ iw,t _ jw,a _ iw,a _ jw,atT _ iw,atT _ jw,eq]

end Policies
end Arena
end IU13B1.Neeman
