import IU13BMountPolicyAdvance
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

theorem Stable.even (iw : M.mem i M.omega) (same : M.app G (M.app Clock i) = M.app E (M.app Clock i)) :
    M.app p (M.app Clock i) = M.app p' (M.app Clock i) ∧
      M.app G (M.succ (M.app Clock i)) = M.app E (M.succ (M.app Clock i)) := by
  have cw := (m₀.clock.1.2 _ iw).1
  have half := (on_clock m₀.clock iw).1
  obtain ⟨_,v,e⟩ := m₀.eval im τ cw
  obtain ⟨_,w,h⟩ := m₀.eval im σ cw
  have a := e half
  rw [same,←h half] at a
  exact ⟨a,by rw [v,w,same,a]⟩

theorem Stable.cycle (first : Current.Read M Clock p l r) (second : Current.Read M Clock p' x y)
    (iw : M.mem i M.omega) (same : M.app G (M.app Clock i) = M.app E (M.app Clock i))
    (bit : M.mem i r ↔ M.mem i y) :
    M.app G (M.app Clock (M.succ i)) = M.app E (M.app Clock (M.succ i)) := by
  have od := (m₀.even im τ σ iw same).2
  have ow := M.laws.infinity.1.2 _ (m₀.clock.1.2 _ iw).1
  have eb := ((first.2 _ iw).2.trans bit).trans (second.2 _ iw).2.symm
  have ee : M.app p (M.succ (M.app Clock i)) = M.app p' (M.succ (M.app Clock i)) := by
    rcases (IU11121.Forcing.two_iff M.laws _).mp (first.1.2 _ ow).1 with eq|eq
    · rcases (IU11121.Forcing.two_iff M.laws _).mp (second.1.2 _ ow).1 with e|e
      · exact eq.trans e.symm
      exact (eb.mpr e).trans e.symm
    exact eq.trans (eb.mp eq).symm
  rw [m₀.clock.2.2.1 _ iw,(m₀.eval im τ ow).2.1,(m₀.eval im σ ow).2.1,od,ee]

end Policies
end Arena
end IU13B1.Neeman
