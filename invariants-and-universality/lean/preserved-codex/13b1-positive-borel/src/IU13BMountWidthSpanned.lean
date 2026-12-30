import IU13BMountWidthBridge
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
variable (b₀ : Bridge M α V Y j κ ρ L l r)
include b₀

theorem Bridge.tables (a : Inaccessible M δ) (v : Large.levels M δ W)
    (ad : M.mem α δ) (rd : M.mem ρ δ) :
    ∃ E F H K I J D A, SourceTables M (M.app W δ) κ ρ E F H K l r ∧
      Kit M (M.app V α) Y j κ ρ I J D A E F H := by
  have kd := a.1.1.1 _ ad _ b₀.small
  have src := initial_stock b₀.cut.2.2.1 b₀.cut.2.1 b₀.levels
  obtain ⟨E,F,H,K,t⟩ := write_across a v kd rd b₀.crit.2.1 b₀.elem src.toFiniteCore b₀.trans
    b₀.cut b₀.levels b₀.small (fun _ h => h) b₀.jump b₀.fixed b₀.lists
  obtain ⟨I,J,D,A,kit⟩ := t.kit
  exact ⟨E,F,H,K,I,J,D,A,⟨t.crit,t.supp,t.unary,t.binary,t.ternary,t.book,t.domains,
    kit.read_digits a v kd b₀.digits,t.boolean,t.normal,t.cylinders,t.complete⟩,kit⟩

theorem Bridge.local_test
    (kit : Kit M (M.app V α) Y j κ ρ I J D A E F H)
    (plane : Plane M (M.app V α) κ ρ E F H T R P G)
    (el : Elementary M (M.app V α) P f)
    (co : Constants M (M.app V α) κ G M.omega P f)
    (wr : M.mem M.omega ρ) :
    (∀ i, M.mem i κ → M.app f i = i) ∧ M.sub ρ (M.app f κ) ∧ M.sub L P ∧
    ∀ x, M.mem x (M.app V α) → ∀ y, M.mem y L → (M.mem y (M.app f x) ↔ M.mem y (M.app j x)) := by
  obtain ⟨c,fac⟩ := kit.factor plane
  obtain ⟨sub,fix⟩ := fac.fixes plane.trans b₀.closure (b₀.cover kit plane fac)
  have square {x : M.obj} (h : M.mem x (M.app V α)) := kit.square plane fac co wr h
  have test x (xx : M.mem x (M.app V α)) y (yl : M.mem y L) :
      M.mem y (M.app f x) ↔ M.mem y (M.app j x) := by
    have t := fac.member _ _ (sub _ yl) (el.1.2 _ xx).1
    rw [fix _ yl,square xx] at t
    exact t.symm
  refine ⟨?_,fun i ir => (test _ kit.crit _ (b₀.region _ ir)).mpr (b₀.jump i ir),sub,test⟩
  intro i ik
  have ix := kit.core.trans _ kit.crit _ ik
  have il := b₀.closure _ (b₀.region _ b₀.above) _ ik
  exact fac.inj _ _ (el.1.2 _ ix).1 (sub _ il)
    ((square ix).trans ((b₀.fixed _ ik).trans (fix _ il).symm))
end Derived
end IU13B1.Neeman
