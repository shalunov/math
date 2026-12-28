import IU13BNativeFullFrozenProjection
import IU13BNativeLevyOrdinalBound

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B1.Large IU13B1.Skipped
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode
open IU13B2.Dyadic.InternalTree.Construction IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Loom IU11121.Forcing IU11121.Extension

namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

def LevyGameSign (M : ZFCModel.{0}) (δ κ : M.obj) (P : M.obj → M.obj → Prop)
    (F : FrozenGameProgram M) (U : M.obj) :=
  (∀ l r, real M l → real M r → (P l r ↔ PackedGameBranch M κ U l r)) ∧
  ∀ (G : Set M.obj) (g : Generic (levyOrder M δ) G),
    let N := levyPresentation M δ
    let E := extension N g
    let e := checkInclusion N g
    ∀ l r, ((F.image e).eval l r ↔ PackedGameBranch E (e.j κ) (e.j U) l r)

theorem levy_game_sign {δ κ : M.obj} {P : M.obj → M.obj → Prop}
    (hδ : Inaccessible M δ) (below : M.mem M.omegaTwo δ) (dκ : M.mem δ κ)
    (hk : IU13B1.Large.Measurable M κ) (h : Two M P) :
    ∃ F U, LevyGameSign M δ κ P F U := by
  obtain ⟨π,grid⟩ := Cross.grid_exists M
  obtain ⟨F,U,_,base,stable⟩ := freeze_actual_packed_payoff grid h
    (retained_ordinal_alphabet below dκ hk)
  refine ⟨F,U,base,?_⟩
  intro G g
  let N := levyPresentation M δ
  let e := checkInclusion N g
  exact stable _ e (levy_retains_alphabet hδ dκ hk g).2

def LevyGamePair (M : ZFCModel.{0}) (δ κ R : M.obj) :=
  ∃ P N U W, LevyGameSign M δ κ (M.atPair R) P U ∧
    LevyGameSign M δ κ (fun l r => ¬M.atPair R l r) N W

theorem actual_levy_game_trees {V : ZFCModel.{0}} {P L T D : V.obj} {φ ψ : Formula}
    {G : Set V.obj} (sys : System V P L T D φ ψ)
    (N : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {δ κ : (extension N g).obj} (b : IU13B1.Sparse.NativeBinaryObstruction sys N g δ κ)
    (wood : Woodin (extension N g) δ) (below : (extension N g).mem (extension N g).omegaTwo δ)
    (dκ : (extension N g).mem δ κ) (hk : IU13B1.Large.Measurable (extension N g) κ) :
    let E := extension N g
    ∃ R S, LevyGamePair E δ κ R ∧ LevyGamePair E δ κ S ∧ (¬won E R ∨ ¬won E S) := by
  obtain ⟨R,S,r₁,r₂,s₁,s₂,no⟩ := IU13B1.Sparse.actual_binary_obstruction_classes sys N g b
  obtain ⟨a,U,ha⟩ := levy_game_sign wood.1 below dκ hk r₁
  obtain ⟨b,V,hb⟩ := levy_game_sign wood.1 below dκ hk r₂
  obtain ⟨c,W,hc⟩ := levy_game_sign wood.1 below dκ hk s₁
  obtain ⟨d,X,hd⟩ := levy_game_sign wood.1 below dκ hk s₂
  exact ⟨R,S,⟨a,b,U,V,ha,hb⟩,⟨c,d,W,X,hc,hd⟩,no⟩

end IU13B1.NativeProjection
