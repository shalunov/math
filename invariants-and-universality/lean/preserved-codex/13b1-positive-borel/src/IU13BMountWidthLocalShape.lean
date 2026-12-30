import IU13BMountWidthRowCheckIff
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
theorem local_shape (p : Shape) (core : Local M X)
    (kx : M.mem κ X) (dx : M.mem D X) (sx : M.mem S X) (ux : M.mem U X)
    (prod : M.Product κ κ I) (cube : M.Product I κ D) :
    ∃ A, M.mem A X ∧ M.sub A D ∧ ∀ v, Within M κ v → (Hit M A v ↔ p.test M S U v) := by
  obtain ⟨A,ax,read⟩ := core.sep dx (core.ordered sx ux) _ (row_check_adm M p)
  refine ⟨A,ax,fun _ h => ((read _).mp h).1,?_⟩
  intro v w
  have h : Within M X v := fun i => core.trans _ kx _ (w i)
  have box : M.mem (M.ordered (M.ordered (v 0) (v 1)) (v 2)) D :=
    (cube _).mpr ⟨_,_,(prod _).mpr ⟨_,_,w 0,w 1,rfl⟩,w 2,rfl⟩
  exact (read _).trans ((and_iff_right box).trans (row_check_iff core.toFiniteCore sx ux p v h))
end Derived
end IU13B1.Neeman
