import IU13BMountCurrentShift
import IU13BMountCurrentCheckDelay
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

def Hit (M : ZFCModel.{0}) (Clock Γ S l r : M.obj) :=
  ∃ p t f, Read M Clock p l r ∧ Through M Γ S p t f

def Contest (M : ZFCModel.{0}) (Clock Γ S : M.obj) (P : M.obj → M.obj → Prop) :=
  (∀ l r, real M l → real M r → (P l r ↔ Hit M Clock Γ S l r)) ∧
  (∀ p l r, real M l → real M r → Read M Clock p l r → P l r → ∃ f, Every M Γ S p f) ∧
  M.mem (M.ordered (M.ordered M.empty M.empty) M.empty) S ∧
  ∀ s t f j q b u, M.mem (M.ordered (M.ordered s t) f) S →
    M.mem j M.omega → M.Map q j M.two → M.sub q s →
    M.Map b j M.omega → M.sub b t → M.Map u j Γ → M.sub u f →
    M.mem (M.ordered (M.ordered q b) u) S

theorem contest {P : M.obj → M.obj → Prop}
    (clk : GStarBinaryClock M Clock) (d : Delay M D S Γ Z)
    (live : ∀ p l r, real M l → real M r → Read M Clock p l r →
      (P l r ↔ ∃ f, Every M Γ Z p f) ∧
      ∀ t, M.Map t M.omega M.omega → (P l r ↔ ∃ f, Through M Γ Z p t f)) :
    Contest M Clock Γ Z P := by
  refine ⟨?_,fun _ _ _ lr rr read => (live _ _ _ lr rr read).1.mp,d.start,
    fun _ _ _ _ _ _ _ h => d.initial h⟩
  intro l r lr rr
  constructor
  · intro h
    obtain ⟨p,read⟩ := interleave clk l r
    obtain ⟨t,tm,_⟩ := M.refl_bound M.omega
    obtain ⟨f,t₀⟩ := ((live _ _ _ lr rr read).2 _ tm).mp h
    exact ⟨p,t,f,read,t₀⟩
  rintro ⟨p,t,f,read,h⟩
  exact ((live _ _ _ lr rr read).2 t h.2.1).mpr ⟨f,h⟩

theorem Board.follow (b : Board M Clock Γ π κ C S) (clk : GStarBinaryClock M Clock)
    (d : Delay M D S Γ Z) (stay : Stay M D) :
    Contest M Clock Γ Z (GameTreeProjects M π κ C) := by
  apply contest clk d
  intro p l r _lr _rr read
  exact b.delay_play d stay.1 ⟨read.1,read.1,fun i iw => by rw [stay.2 _ iw]⟩ read

theorem Board.lead (b : Board M Clock Γ π κ C S) (clk : GStarBinaryClock M Clock)
    (d : Delay M D S Γ Z) (step : Advance M D)
    {drop : M.obj} (drops : ∀ l, real M l → DropBit M l (M.app drop l)) :
    Contest M Clock Γ Z (fun l r => GameTreeProjects M π κ C r (M.app drop l)) := by
  apply contest clk d
  intro p l r _lr _rr read
  obtain ⟨q,f,qr⟩ := step.raw clk read (drops l _lr)
  exact b.delay_play d step.1 f qr
end Current
end Arena
end IU13B1.Neeman
