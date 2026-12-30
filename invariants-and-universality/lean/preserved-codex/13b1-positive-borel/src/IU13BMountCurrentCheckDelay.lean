import IU13BMountCurrentCheckOffset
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


theorem delay_check (o : Offset M D) (d : Delay M D S Γ Z) :
    Delay E (ι.j D) (ι.j S) (ι.j Γ) (ι.j Z) := by
  intro v
  constructor
  · intro hit
    obtain ⟨z,zh,rfl⟩ := (ι.members _ _).mp hit
    obtain ⟨k,s,t,f,rfl,kw,sm,tm,fm,w⟩ := (d _).mp zh
    exact ⟨ι.j k,ι.j s,ι.j t,ι.j f,by rw [ι.ordered,ι.ordered],nat_up ι kw,
      (two_check ι) ▸ lift_map ι sm,ι.natural ▸ lift_map ι tm,lift_map ι fm,
      (tests_check ι o kw).mpr w⟩
  rintro ⟨k,s,t,f,rfl,kw,sm,tm,fm,w⟩
  obtain ⟨n,nw,rfl⟩ := nat_down ι kw
  rw [← two_check ι] at sm
  rw [← ι.natural] at tm
  obtain ⟨s₀,a,rfl⟩ := inclusion_finite_map_old ι nw sm
  obtain ⟨t₀,b,rfl⟩ := inclusion_finite_map_old ι nw tm
  obtain ⟨f₀,c,rfl⟩ := inclusion_finite_map_old ι nw fm
  rw [← ι.ordered,← ι.ordered,ι.mem]
  exact d.read.mpr ⟨n,nw,a,b,c,(tests_check ι o nw).mp w⟩
end Current
end Arena
end IU13B1.Neeman
