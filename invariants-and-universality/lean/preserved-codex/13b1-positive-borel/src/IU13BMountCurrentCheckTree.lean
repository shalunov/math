import IU13BMountCurrentCheckSlice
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


theorem windows_check (clk : GStarBinaryClock M Clock)
    (abc : Alphabet M κ Γ) (fm : M.Map f k Γ) :
    Windows E (ι.j Clock) E.one E.omega (ι.j T) (ι.j κ) (ι.j k) (ι.j s) (ι.j f) ↔
      Windows M Clock M.one M.omega T κ k s f := by
  constructor
  · intro w n m nw nk nm mk
    exact (slice_check ι clk abc fm nw nk).mp
      (w _ _ (nat_up ι nw) (sub_image ι nk) ((ι.graph _ _ _).mpr nm) (sub_image ι mk))
  intro w n m nw nk nm mk
  obtain ⟨i,iw,rfl⟩ := nat_down ι nw
  have eq := (map_at (lift_map ι clk.1) nm).symm.trans (lift_app ι clk.1 iw)
  rw [eq] at mk
  exact (slice_check ι clk abc fm iw (sub_back ι nk)).mpr
    (w _ _ iw (sub_back ι nk) (clk.1.2 _ iw).2 (sub_back ι mk))

/-- All internal finite levels lift and reflect along inclusion. No oldness
of completed plays or their witnessing branches is required. -/
theorem tree_check (clk : GStarBinaryClock M Clock)
    (abc : Alphabet M κ Γ) (tree : Tree M Clock T κ Γ S) :
    Tree E (ι.j Clock) (ι.j T) (ι.j κ) (ι.j Γ) (ι.j S) := by
  intro v
  constructor
  · intro hit
    obtain ⟨z,zh,rfl⟩ := (ι.members _ _).mp hit
    obtain ⟨k,s,t,f,rfl,kw,sm,tm,fm,w⟩ := (tree _).mp zh
    exact ⟨ι.j k,ι.j s,ι.j t,ι.j f,by rw [ι.ordered,ι.ordered],nat_up ι kw,
      (two_check ι) ▸ lift_map ι sm,ι.natural ▸ lift_map ι tm,lift_map ι fm,
      (windows_check ι clk abc fm).mpr w⟩
  rintro ⟨k,s,t,f,rfl,kw,sm,tm,fm,w⟩
  obtain ⟨n,nw,rfl⟩ := nat_down ι kw
  rw [← two_check ι] at sm
  rw [← ι.natural] at tm
  obtain ⟨s₀,a,rfl⟩ := inclusion_finite_map_old ι nw sm
  obtain ⟨t₀,b,rfl⟩ := inclusion_finite_map_old ι nw tm
  obtain ⟨f₀,c,rfl⟩ := inclusion_finite_map_old ι nw fm
  rw [← ι.ordered,← ι.ordered,ι.mem]
  exact tree.read.mpr ⟨n,nw,a,b,c,(windows_check ι clk abc c).mp w⟩
end Current
end Arena
end IU13B1.Neeman
