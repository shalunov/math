import IU13BMountPolicyEven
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
variable (m₀ : Stable M Clock H N L Y I Z O raw A typ act start)
include m₀
variable (im : M.Map ii H Y) (legal : ∀ h, M.mem h H → M.atPair A h (M.app ii h))
include im
variable (τ : Trace M M.omega M.empty M.two Clock N L ii typ raw act start G p)
include τ
variable (σ : Trace M M.omega M.empty M.two Clock N L ii typ raw act start E p')
include σ

theorem Stable.matching (first : Current.Read M Clock p l r) (second : Current.Read M Clock p' x y) :
    ∀ i, M.mem i M.omega → (∀ k, M.mem k i → (M.mem k r ↔ M.mem k y)) →
      M.app G (M.app Clock i) = M.app E (M.app Clock i) := by
  let U := fun i => ∀ j h z, M.atPair Clock i j → M.atPair G j h → M.atPair E j z →
    (∀ k, M.mem k i → (M.mem k r ↔ M.mem k y)) → h = z
  have all : ∀ i, M.mem i M.omega → U i := by
    refine M.induct (push Clock (push G (push E (push r (M.env y)))))
      (fun s => ∀ j h z, M.atPair (s 1) (s 0) j → M.atPair (s 2) j h → M.atPair (s 3) j z →
        (∀ k, M.mem k (s 0) → (M.mem k (s 4) ↔ M.mem k (s 5))) → h = z)
      (by sets16410) ?_ ?_
    · change U M.empty
      intro j h z c u v _
      obtain rfl : j = M.empty := (map_at m₀.clock.1 c).symm.trans m₀.clock.2.1
      rw [←map_at τ.1 u,←map_at σ.1 v,map_at τ.1 τ.2.2.1,map_at σ.1 σ.2.2.1]
    intro i iw ih
    change U i at ih
    change U (M.succ i)
    intro j h z c u v bits
    obtain ⟨cw,cg⟩ := m₀.clock.1.2 _ iw
    have old := ih _ _ _ cg (τ.1.2 _ cw).2 (σ.1.2 _ cw).2
      (fun k ki => bits k ((M.mem_succ _ _).mpr (.inl ki)))
    rw [←map_at τ.1 u,←map_at σ.1 v,←map_at m₀.clock.1 c]
    exact m₀.cycle im τ σ first second iw old (bits i ((M.mem_succ _ _).mpr (.inr rfl)))
  intro i iw
  obtain ⟨cw,cg⟩ := m₀.clock.1.2 _ iw
  exact all _ iw _ _ _ cg (τ.1.2 _ cw).2 (σ.1.2 _ cw).2

end Policies
end Arena
end IU13B1.Neeman
