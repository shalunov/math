import IU13BMountRegistered
import IU13BNativeMSOriginalExactTypedLevyNoGap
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
open IU13B1.RankClock IU13B1.RankClock.Rule5
variable {Clock K Tree θ Tower νL Pool Par Subtype High Cap : M.obj}
open IU13B1.Skipped IU13B.ModelBT IU13B2.Dyadic.InternalTree.Rise
variable {V I k : M.obj}

def Signed (M : ZFCModel.{0}) (δ κ V Clock B : M.obj) :=
  ∃ π U W, Grid M π ∧
    (∃ F d, OrdinalGameTree M F d κ U) ∧
    (∃ F d, OrdinalGameTree M F d κ W) ∧
    (∀ l r, real M l → real M r → (GameTreeProjects M π κ U l r ↔ M.atPair B l r) ∧
      (GameTreeProjects M π κ W l r ↔ ¬M.atPair B l r)) ∧
    (∀ G (g : Generic (levyOrder M δ) G),
      let A := levyPresentation M δ
      let E := extension A g
      let e := checkInclusion A g
      ¬MissingBranch E (e.j π) (e.j κ) (e.j U) (e.j W) ∧
      ¬BothBranches E (e.j π) (e.j κ) (e.j U) (e.j W)) ∧
    ∀ Pool Par Subtype High Cap, M.sub (M.app V δ) Pool → M.mem Par (M.app V δ) →
      Program M δ V Clock Pool Par Subtype High Cap π U (M.atPair B) ∧
      Program M δ V Clock Pool Par Subtype High Cap π W (fun x y => ¬M.atPair B x y)

theorem both_signs (wd : Woodin M δ) (below : M.mem M.omegaTwo δ)
    (dk : M.mem δ κ) (mk : Large.Measurable M κ)
    (lev : levels M δ V) (clk : HistoryMark.GStarBinaryClock M Clock)
    (pos : Two M (M.atPair B)) (neg : Two M (fun x y => ¬M.atPair B x y)) :
    Signed M δ κ V Clock B := by
  obtain ⟨π,U,W,grid,⟨F,d,tree⟩,⟨H,h,opp⟩,sgn,cov⟩ :=
    actual_original_two_typed_numeric_games_have_no_levy_gap wd below dk mk pos neg
  refine ⟨π,U,W,grid,⟨F,d,tree⟩,⟨H,h,opp⟩,sgn,cov,?_⟩
  intro Pool Par Subtype High Cap pool parδ
  exact ⟨register_sign wd lev pool parδ clk Subtype High Cap mk.1.1 dk tree grid
      (fun _ _ l r => (sgn _ _ l r).1),
    register_sign wd lev pool parδ clk Subtype High Cap mk.1.1 dk opp grid
      (fun _ _ l r => (sgn _ _ l r).2)⟩

end Arena
end IU13B1.Neeman
