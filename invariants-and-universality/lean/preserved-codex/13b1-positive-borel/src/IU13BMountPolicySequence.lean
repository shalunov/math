import IU13BMountPolicyRich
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

theorem Nice.indices :
    ∃ T, M.Map T M.omega M.omega ∧
      ∀ n, M.mem n M.omega → M.app T n = M.app V (M.app G n) ∧
        LeastLegal M A F (M.app G n) (M.app T n) ∧
          M.app ii (M.app G n) = M.app F (M.app T n) ∧ M.atPair A (M.app G n) (M.app ii (M.app G n)) := by
  have gm : M.Map G M.omega H :=
    ⟨τ.1.1,fun _ iw => ⟨a₀.policy.inside _ (τ.1.2 _ iw).1,(τ.1.2 _ iw).2⟩⟩
  obtain ⟨T,tm,e⟩ := gstar_history_track gm a₀.indexes
  exact ⟨T,tm,fun n nw => ⟨e _ nw,by rw [e _ nw]; exact a₀.first _ (gm.2 _ nw).1⟩⟩

omit a₀ τ in
theorem least_crossing (tm : M.Map T M.omega M.omega) (inj : M.InjOn T M.omega)
    (iw : M.mem i M.omega) :
    ∃ n, M.mem n M.omega ∧ ¬ M.mem (M.app T n) i ∧
      ∀ j, M.mem j n → M.mem (M.app T j) i := by
  obtain ⟨R,r⟩ := M.cut M.omega (push T (M.env i))
    (fun s => ∃ z, M.atPair (s 1) (s 0) z ∧ ¬M.mem z (s 2)) (by sets16410)
  have test j : M.mem j R ↔ M.mem j M.omega ∧ ¬M.mem (M.app T j) i := by
    refine (r _).trans ⟨?_,fun h => ⟨h.1,_,(tm.2 _ h.1).2,h.2⟩⟩
    rintro ⟨jw,z,h,k⟩
    change M.atPair T j z at h
    exact ⟨jw,by rw [map_at tm h];exact k⟩
  obtain ⟨k,kw,lt⟩ := internal_natural_injection_cofinal tm inj iw
  have rk := (test _).mpr ⟨kw,fun m => not_self M i (M.omega_ord.2.1 _ iw _ m _ lt)⟩
  obtain ⟨n,rn,fnd⟩ := M.laws.foundation R (fun e => M.laws.empty_spec _ (e ▸ rk))
  obtain ⟨nw,u⟩ := (test _).mp rn
  exact ⟨n,nw,u,fun _ jn => Classical.byContradiction fun no => fnd _ jn
    ((test _).mpr ⟨M.omega_ord.1 _ nw _ jn,no⟩)⟩

end Policies
end Arena
end IU13B1.Neeman
