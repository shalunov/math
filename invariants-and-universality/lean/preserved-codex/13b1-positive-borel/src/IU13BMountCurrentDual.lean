import IU13BMountCurrentContest
import IU13BMountSigned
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
open IU13B1.Skipped IU13B.ModelBT IU13B2.Dyadic.InternalTree.Rise
variable {E : ZFCModel.{0}} {X C₀ C₁ O Y₀ Y₁ drop : M.obj}

def Drop (V : ZFCModel.{0}) (d : V.obj) :=
  V.Map d (V.power V.omega) (V.power V.omega) ∧ ∀ l, real V l → DropBit V l (V.app d l)

def TwoTrees (V : ZFCModel.{0}) (Clock Γ π κ U W Z Y : V.obj) :=
  GStarBinaryClock V Clock ∧ Alphabet V κ Γ ∧
    (∀ d, Drop V d → Contest V Clock Γ Z (fun l r => GameTreeProjects V π κ U r (V.app d l))) ∧
    Contest V Clock Γ Y (GameTreeProjects V π κ W)

def Dual (V : ZFCModel.{0}) (δ κ Clock Γ B Z Y : V.obj) :=
  ∃ π U W, Grid V π ∧
    (∀ l r, real V l → real V r → (GameTreeProjects V π κ U l r ↔ V.atPair B l r) ∧
      (GameTreeProjects V π κ W l r ↔ ¬V.atPair B l r)) ∧
    TwoTrees V Clock Γ π κ U W Z Y ∧
    (∀ {E : ZFCModel.{0}} (e : Inclusion V E),
      TwoTrees E (e.j Clock) (e.j Γ) (e.j π) (e.j κ) (e.j U) (e.j W) (e.j Z) (e.j Y)) ∧
    ∀ G (g : Generic (levyOrder V δ) G),
      let A := levyPresentation V δ
      let E := extension A g
      let e := checkInclusion A g
      ¬MissingBranch E (e.j π) (e.j κ) (e.j U) (e.j W) ∧
      ¬BothBranches E (e.j π) (e.j κ) (e.j U) (e.j W)

theorem dual (grid : Grid M π)
    (ut : OrdinalGameTree M F d κ U) (wt : OrdinalGameTree M H h κ W)
    (clk : GStarBinaryClock M Clock) (abc : Alphabet M κ Γ) :
    ∃ Z Y, TwoTrees M Clock Γ π κ U W Z Y ∧
      ∀ {E : ZFCModel.{0}} (ι : Inclusion M E),
        TwoTrees E (ι.j Clock) (ι.j Γ) (ι.j π) (ι.j κ) (ι.j U) (ι.j W) (ι.j Z) (ι.j Y) := by
  obtain ⟨⟨O,stay⟩,D,adv⟩ := offsets M
  obtain ⟨X,bx,xx⟩ := board ut grid clk abc
  obtain ⟨N,bn,nn⟩ := board wt grid clk abc
  obtain ⟨Z,z⟩ := delay M D X Γ
  obtain ⟨Y,y⟩ := delay M O N Γ
  refine ⟨Z,Y,⟨clk,abc,fun _ r => bx.lead clk z adv r.2,bn.follow clk y stay⟩,?_⟩
  intro E ι
  have ea : Advance E (ι.j D) := by
    refine ⟨offset_check ι adv.1,?_⟩
    intro n nw
    obtain ⟨i,iw,rfl⟩ := nat_down ι nw
    rw [lift_app ι adv.1.1 iw,adv.2 _ iw,ι.succ]
  have es : Stay E (ι.j O) := by
    refine ⟨offset_check ι stay.1,?_⟩
    intro n nw
    obtain ⟨i,iw,rfl⟩ := nat_down ι nw
    rw [lift_app ι stay.1.1 iw,stay.2 _ iw]
  have c := clock_check ι clk
  exact ⟨c,alphabet_check ι abc,
    fun _ r => (xx ι).lead c (delay_check ι adv.1 z) ea r.2,
    (nn ι).follow c (delay_check ι stay.1 y) es⟩

theorem from_signed {V : M.obj} (src : Signed M δ κ V Clock B)
    (clk : GStarBinaryClock M Clock) (abc : Alphabet M κ Γ) :
    ∃ Z Y, Dual M δ κ Clock Γ B Z Y := by
  obtain ⟨π,U,W,g,⟨F,d,ut⟩,⟨H,h,wt⟩,sgn,cov,_⟩ := src
  obtain ⟨Z,Y,ground,transfer⟩ := dual g ut wt clk abc
  exact ⟨Z,Y,π,U,W,g,sgn,ground,transfer,cov⟩
end Current
end Arena
end IU13B1.Neeman
