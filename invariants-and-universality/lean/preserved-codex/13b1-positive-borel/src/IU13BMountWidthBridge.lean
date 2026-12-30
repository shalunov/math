import IU13BMountWidthJoined
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
open IU16410.ZFCModel.Bank13B2 IU13B1.RankClock
namespace Derived
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T G J μ p q x y a z N R π α e θ β f h b c δ W' : M.obj}
set_option maxHeartbeats 20000000
open RankSets

def Spans (M : ZFCModel.{0}) (κ ρ j B L : M.obj) :=
  ∃ U g, M.sub U κ ∧ M.Map g U B ∧
    ∀ x, M.mem x L → ∃ i, M.mem i ρ ∧ M.mem i (M.app j U) ∧ M.atPair (M.app j g) i x

structure Bridge (M : ZFCModel.{0}) (α V Y j κ ρ L l r : M.obj) : Prop where
  cut : Inaccessible M α
  levels : Large.levels M α V
  small : M.mem κ α
  above : M.mem κ ρ
  elem : Elementary M (M.app V α) Y j
  trans : M.isTrans Y
  fixed : ∀ i, M.mem i κ → M.app j i = i
  jump : M.sub ρ (M.app j κ)
  lists : HasLists M Y ρ
  digits : OnDigits M κ ρ j l r
  closure : M.isTrans L
  region : M.sub ρ L
  spans : Spans M κ ρ j (M.app V κ) L

variable (b₀ : Bridge M α V Y j κ ρ L l r)
include b₀

theorem Bridge.crit : Inaccessible M κ :=
  inaccessible_critical b₀.cut b₀.levels b₀.small b₀.elem b₀.trans (b₀.jump _ b₀.above) b₀.fixed

theorem Bridge.cover (kit : Kit M (M.app V α) Y j κ ρ I J D A E F H)
    (m : Plane M (M.app V α) κ ρ E F H T R P G)
    (fac : Factor M (M.app V α) Y j κ ρ E G P c) :
    ∀ x, M.mem x L → ∃ y, M.mem y P ∧ M.app c y = x := by
  obtain ⟨U,f,ds,fm,read⟩ := b₀.spans
  have dr := rank_subset_mem b₀.levels kit.crit ds
  have kr : M.mem (M.app V κ) (M.app V α) :=
    (b₀.levels.2 _ (at_top _ _) _).mpr ⟨κ,b₀.small,fun _ a => a⟩
  have fx := rank_map_mem b₀.cut b₀.levels dr kr fm
  have mx : M.Map f U (M.app V α) :=
    ⟨fm.1,fun _ q => ⟨kit.core.trans _ kr _ (fm.2 _ q).1,(fm.2 _ q).2⟩⟩
  intro x xr
  obtain ⟨a,ar,ad,hit⟩ := read _ xr
  have u : Entry M (M.app V α) κ ρ E f a := ⟨fx,ar,U,_,⟨ds,LevyGraph.of_map mx⟩,
    (kit.unary.map.2 _ ((M.laws.power_spec _ _).mpr ds)).2,(kit.unary.read _ _ ds).mpr ⟨ar,ad⟩⟩
  exact ⟨_,(m.map.2 _ (u.stock m.terms)).1,(fac.read _ _ u).trans ((kit.evaluate m u).2.2 _ hit)⟩
end Derived
end IU13B1.Neeman
