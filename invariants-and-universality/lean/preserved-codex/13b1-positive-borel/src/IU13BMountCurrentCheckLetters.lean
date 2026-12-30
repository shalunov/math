import IU13BMountCurrentInput
import IU13BNativeFullFrozenProjection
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
variable {E : ZFCModel.{0}} (ι : Inclusion M E)


theorem one_check : ι.j M.one = E.one := (ι.succ _).trans (congrArg E.succ ι.zero)
theorem two_check : ι.j M.two = E.two := (ι.succ _).trans (congrArg E.succ (one_check ι))
theorem sub_back (h : E.sub (ι.j u) (ι.j v)) : M.sub u v :=
  fun _ a => (ι.mem _ _).mp (h _ ((ι.mem _ _).mpr a))

theorem nat_down {y : E.obj} (h : E.mem y E.omega) : ∃ i, M.mem i M.omega ∧ ι.j i = y :=
  (ι.members _ _).mp (ι.natural.symm ▸ h)

theorem nat_up (h : M.mem i M.omega) : E.mem (ι.j i) E.omega := ι.natural ▸ (ι.mem _ _).mpr h

theorem alphabet_check (a : Alphabet M κ Γ) : Alphabet E (ι.j κ) (ι.j Γ) := by
  intro w
  rw [ι.members]
  constructor
  · rintro ⟨v,u,rfl⟩
    obtain ⟨b,c,e,β,b₂,c₂,e₂,βκ,rfl⟩ := (a _).mp u
    rw [← two_check ι]
    exact ⟨_,_,_,_,(ι.mem _ _).mpr b₂,(ι.mem _ _).mpr c₂,(ι.mem _ _).mpr e₂,
      (ι.mem _ _).mpr βκ,by simp only [ι.ordered]⟩
  rintro ⟨b,c,e,β,b₂,c₂,e₂,βκ,rfl⟩
  rw [← two_check ι] at b₂ c₂ e₂
  obtain ⟨b₀,bb,rfl⟩ := (ι.members _ _).mp b₂
  obtain ⟨c₀,cc,rfl⟩ := (ι.members _ _).mp c₂
  obtain ⟨e₀,ee,rfl⟩ := (ι.members _ _).mp e₂
  obtain ⟨β₀,kk,rfl⟩ := (ι.members _ _).mp βκ
  exact ⟨_,(a _).mpr ⟨_,_,_,_,bb,cc,ee,kk,rfl⟩,by simp only [ι.ordered]⟩

theorem clock_check (clk : GStarBinaryClock M Clock) : GStarBinaryClock E (ι.j Clock) := by
  have m : E.Map (ι.j Clock) E.omega E.omega := ι.natural ▸ lift_map ι clk.1
  refine ⟨m,?_,?_,?_,?_⟩
  · rw [← ι.zero,lift_app ι clk.1 M.laws.infinity.1.1,clk.2.1]
  · intro n nw
    obtain ⟨i,iw,rfl⟩ := nat_down ι nw
    rw [← ι.succ,lift_app ι clk.1 (M.laws.infinity.1.2 _ iw),clk.2.2.1 _ iw,
      lift_app ι clk.1 iw,ι.succ,ι.succ]
  · intro i j iw jw ij
    obtain ⟨a,aw,rfl⟩ := nat_down ι iw
    obtain ⟨b,bw,rfl⟩ := nat_down ι jw
    rw [lift_app ι clk.1 aw,lift_app ι clk.1 bw,← ι.succ,ι.mem]
    exact clk.2.2.2.1 _ _ aw bw ((ι.mem _ _).mp ij)
  intro k kw
  obtain ⟨r,rw,rfl⟩ := nat_down ι kw
  obtain ⟨n,nw,par⟩ := clk.2.2.2.2 _ rw
  refine ⟨ι.j n,nat_up ι nw,?_⟩
  rw [lift_app ι clk.1 nw,← ι.succ]
  exact par.imp (congrArg ι.j) (congrArg ι.j)
end Current
end Arena
end IU13B1.Neeman
