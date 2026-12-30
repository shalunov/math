import IU13BMountCurrentCheckLetters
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


theorem visible_check (clk : GStarBinaryClock M Clock) (nw : M.mem n M.omega) :
    Visible E (ι.j Clock) E.one (ι.j s) (ι.j n) (ι.j l) (ι.j r) ↔
    Visible M Clock M.one s n l r := by
  rw [← one_check ι]
  constructor
  · intro h i hi
    obtain ⟨j,_,a,rfl,b,c⟩ := h _ ((ι.mem _ _).mpr hi)
    have iw := M.omega_ord.1 _ nw _ hi
    have eq := (map_at (lift_map ι clk.1) a).symm.trans (lift_app ι clk.1 iw)
    rw [eq,ι.graph,ι.mem] at b
    rw [eq,← ι.succ,ι.graph,ι.mem] at c
    exact ⟨_,_,(clk.1.2 _ iw).2,rfl,b,c⟩
  intro h i hi
  obtain ⟨j,hj,rfl⟩ := (ι.members _ _).mp hi
  obtain ⟨m,_,a,rfl,b,c⟩ := h _ hj
  exact ⟨_,_,(ι.graph _ _ _).mpr a,(ι.succ _),by rwa [ι.graph,ι.mem],by rwa [ι.graph,ι.mem]⟩

theorem digit_check (abc : Alphabet M κ Γ) (inΓ : M.mem w Γ) :
    Digit E E.one (ι.j w) (ι.j i) (ι.j z) (ι.j a) (ι.j x) (ι.j g) ↔
    Digit M M.one w i z a x g := by
  rw [← one_check ι]
  constructor
  · obtain ⟨b,c,e,β,_,_,_,_,eq⟩ := (abc _).mp inΓ
    have h : Letter E (ι.j w) (ι.j b) (ι.j c) (ι.j e) (ι.j β) :=
      letter_iff.mpr (by simp only [eq,ι.ordered])
    rintro ⟨b',c',e',β',u,bz,ca,ex,r⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h.unique u
    have eqj (s : M.obj) : ι.j s = ι.j M.one ↔ s = M.one :=
      ⟨ι.inj _ _,congrArg ι.j⟩
    rw [eqj,ι.mem] at bz ca ex
    exact ⟨_,_,_,_,letter_iff.mpr eq,bz,ca,ex,(ι.graph _ _ _).mp r⟩
  rintro ⟨b,c,e,β,v,bz,ca,ex,r⟩
  have eqj (s : M.obj) : ι.j s = ι.j M.one ↔ s = M.one :=
    ⟨ι.inj _ _,congrArg ι.j⟩
  exact ⟨ι.j b,ι.j c,ι.j e,_,letter_iff.mpr (by simp only [letter_iff.mp v,ι.ordered]),
    by rwa [eqj,ι.mem],by rwa [eqj,ι.mem],by rwa [eqj,ι.mem],(ι.graph _ _ _).mpr r⟩
end Current
end Arena
end IU13B1.Neeman
