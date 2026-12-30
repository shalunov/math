import IU13BMountCurrentDual
import RelayGameJoinAbiNative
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
open IU13B1.RankClock IU13B1.NativeGstar
namespace Current
variable {Clock Γ k i j m β s u v q e Z Y L N α γ b τ φ σ θ χ : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 42000000

/-- Produce the original I strategy by prefixing zero to II's input.
The registered tree still uses the current word, including its first bit. -/
theorem Dual.lead (b : Dual M δ κ Clock Γ B Z Y) (r : ReplyCausal M g)
    (win : ∀ x, real M x → Hit M Clock Γ Z x (M.app g x)) :
    leadWinsOn M (M.atPair B) := by
  obtain ⟨π,U,W,_,sign,board,_,_⟩ := b
  obtain ⟨pad,pm,zeros⟩ := zeroPad_exists M
  obtain ⟨d,dm,drop⟩ := dropBit_exists M
  obtain ⟨f,fm,ev⟩ := internal_real_compose pm r.1
  refine ⟨f,⟨fm,?_⟩,?_⟩
  · intro i iw x y xr yr agree
    rw [ev _ xr,ev _ yr]
    exact r.2 _ iw _ _ (pm.2 _ xr).1 (pm.2 _ yr).1 ((zeros _ xr).agrees iw (zeros _ yr) agree)
  intro y yr
  have py := (pm.2 _ yr).1
  have fy := (fm.2 _ yr).1
  have law := (board.2.2.1 d ⟨dm,drop⟩).1 _ _ py (r.1.2 _ py).1
  have live := law.mpr (win _ py)
  rw [←ev _ yr,(zeros _ yr).drops yr (dm.2 _ py).1 (drop _ py)] at live
  exact (sign _ _ fy yr).1.mp live

theorem Dual.reply (b : Dual M δ κ Clock Γ B Z Y) (r : ReplyCausal M g)
    (win : ∀ x, real M x → Hit M Clock Γ Y x (M.app g x)) :
    replyWinsOn M (fun x y => ¬M.atPair B x y) := by
  obtain ⟨π,U,W,_,sign,board,_,_⟩ := b
  refine ⟨g,r,?_⟩
  intro x xr
  have gx := (r.1.2 _ xr).1
  exact (sign _ _ xr gx).2.mp ((board.2.2.2.1 _ _ xr gx).mpr (win _ xr))

theorem Dual.ground (b : Dual M δ κ Clock Γ B Z Y) (undecided : ¬won M B)
    (r : ReplyCausal M g) :
    (∃ x, real M x ∧ ¬Hit M Clock Γ Z x (M.app g x)) ∧
    (∃ x, real M x ∧ ¬Hit M Clock Γ Y x (M.app g x)) := by
  constructor
  · by_contra h
    exact undecided (won.native_iff.mpr (.inl (b.lead r fun x xr =>
      Classical.byContradiction fun n => h ⟨x,xr,n⟩)))
  by_contra h
  exact undecided (won.native_iff.mpr (.inr (b.reply r fun x xr =>
    Classical.byContradiction fun n => h ⟨x,xr,n⟩)))
end Current
end Arena
end IU13B1.Neeman
