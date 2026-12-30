import IU13BMountDeriveFactor
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T G J μ p q x y a z N R π α e θ β f h b c : M.obj}
open RankSets IU16410.ZFCModel.Bank13B2
namespace Derived
variable (kit : Kit M X Y j κ ρ I J D A E F H)
variable (m : Plane M X κ ρ E F H T R P G)
open IU13B1.RankClock
variable {δ : M.obj} (fac : Factor M X Y j κ ρ E G P c)

include kit m fac in
theorem Kit.square (co : Constants M X κ G a P i) (ar : M.mem a ρ)
    (xx : M.mem x X) : M.app c (M.app i x) = M.app j x := by
  obtain ⟨f,fx,fm,fc,_,rfl,ev₀⟩ := co.values _ xx
  have u := m.total fx fm ar
  have hit := Rule5.quotient_constant_image kit.elem kit.core.trans kit.trans
    fx kit.crit xx fc _ (kit.below _ ar)
  rw [←map_at m.map ev₀]
  exact (fac.read _ _ u).trans ((kit.evaluate m u).2.2 _ hit)

include kit m fac in
theorem Kit.cover
    (d : Inaccessible M δ) (h : levels M δ W) (k : Inaccessible M κ) (kd : M.mem κ δ)
    (rd : M.mem ρ δ) (ha : Inaccessible M ρ)
    (inc : M.sub (M.app W δ) X) (load : M.sub (M.app W ρ) Y) (jump : M.mem ρ (M.app j κ)) :
    ∀ x, M.mem x (M.app W ρ) → ∃ y, M.mem y P ∧ M.app c y = x := by
  obtain ⟨D',f,ds,fm,read⟩ := Rule5.unary_level_decoder d h k kd rd ha kit.elem
    kit.core.trans kit.trans inc load jump
  have dr := Rule5.rank_subset_mem h (h.ordinals d.1.1 (at_top _ _) _ kd) ds
  have kr : M.mem (M.app W κ) (M.app W δ) := (h.2 _ (at_top _ _) _).mpr ⟨_,kd,fun _ a => a⟩
  have fx := inc _ (Rule5.rank_map_mem d h dr kr fm)
  have mx : M.Map f D' X :=
    ⟨fm.1,fun _ q => ⟨kit.core.trans _ (inc _ kr) _ (fm.2 _ q).1,(fm.2 _ q).2⟩⟩
  intro x xr
  obtain ⟨a,ar,ad,hit⟩ := read _ xr
  have u : Entry M X κ ρ E f a := ⟨fx,ar,D',_,⟨ds,LevyGraph.of_map mx⟩,
    (kit.unary.map.2 _ ((M.laws.power_spec _ _).mpr ds)).2,(kit.unary.read _ _ ds).mpr ⟨ar,ad⟩⟩
  exact ⟨_,(m.map.2 _ (u.stock m.terms)).1,(fac.read _ _ u).trans ((kit.evaluate m u).2.2 _ hit)⟩

end Derived
end IU13B1.Neeman
