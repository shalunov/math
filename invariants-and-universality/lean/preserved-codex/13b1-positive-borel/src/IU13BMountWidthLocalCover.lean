import IU13BMountWidthLocalFactor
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

variable (kit : LocalKit M N X Y j κ ρ I J D A E F H)
variable (m : Plane M X κ ρ E F H T R P G)
open IU13B1.RankClock
variable (fac : Factor M X Y j κ ρ E G P c)

include kit m fac in
theorem LocalKit.commutes (co : Constants M X κ G a P i) (ar : M.mem a ρ)
    (xx : M.mem x X) : M.app c (M.app i x) = M.app j x := by
  obtain ⟨f,fx,fm,fc,_,rfl,ev₀⟩ := co.values _ xx
  have u := m.total fx fm ar
  have hit := Rule5.quotient_constant_image kit.elem kit.source.toFiniteCore.trans kit.trans
    fx kit.crit xx fc _ (kit.below _ ar)
  rw [←map_at m.map ev₀]
  exact (fac.read _ _ u).trans ((kit.evaluate m u).2.2 _ hit)


def IndexedSpan (M : ZFCModel.{0}) (X κ ρ j B L : M.obj) :=
  ∃ U g, M.mem U X ∧ M.mem g X ∧ M.sub U κ ∧ M.Map g U B ∧
    ∀ x, M.mem x L → ∃ i, M.mem i ρ ∧ M.mem i (M.app j U) ∧ M.atPair (M.app j g) i x

include kit m fac in
theorem LocalKit.cover (read : IndexedSpan M X κ ρ j B L) (bx : M.sub B X) :
    ∀ x, M.mem x L → ∃ y, M.mem y P ∧ M.app c y = x := by
  obtain ⟨U,f,ux,fx,ds,fm,span⟩ := read
  have mx : M.Map f U X := ⟨fm.1,fun _ q => ⟨bx _ (fm.2 _ q).1,(fm.2 _ q).2⟩⟩
  intro x xr
  obtain ⟨a,ar,ad,hit⟩ := span _ xr
  have u : Entry M X κ ρ E f a := ⟨fx,ar,U,_,⟨ds,LevyGraph.of_map mx⟩,
    kit.unary.apply ux ds,(kit.unary.read _ ux ds _).mpr ⟨ar,ad⟩⟩
  exact ⟨_,(m.map.2 _ (u.stock m.terms)).1,(fac.read _ _ u).trans ((kit.evaluate m u).2.2 _ hit)⟩
end Derived
end IU13B1.Neeman
