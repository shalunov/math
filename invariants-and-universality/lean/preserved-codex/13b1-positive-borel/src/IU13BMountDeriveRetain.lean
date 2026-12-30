import IU13BMountDeriveArity
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}

namespace Derived
variable {I' J' D' C' B' d m a' b' n' δ γ : M.obj}
open IU13B1.RankClock
variable {N₁ N₂ Z₁ Wr : M.obj}
variable (ar : Arity M κ ρ j N₁ N₂ Z₁ U K)
include ar

theorem Arity.cylinders (e : Elementary M X Y j)
    (bk : LayerBook M j ρ D A W)
    (keys : M.Product M.omega (M.power (M.power I')) D)
    (c : Cylinders M κ ρ F W) : Cylinders M κ ρ F K := by
  have read {v b w} (vw : M.mem v M.omega) (m : ∀ t, M.mem t b → M.Map t v κ)
      (q : M.atPair W (M.ordered v b) w) : M.atPair K (M.ordered v b) w := by
    obtain ⟨B,g,h⟩ := ar.call vw m
    have r := (bk.read e keys q).2
    have t := M.laws.ext B w (fun i => (h i).trans (r i).symm)
    exact t ▸ g
  constructor
  · intro n S nw no g
    obtain ⟨B,h,b⟩ := c.base _ _ nw no g
    exact ⟨_,read nw (fun t => (g t).mp) h,b⟩
  intro n S C V nw sc a
  obtain ⟨B,h,b⟩ := c.step _ _ _ _ nw sc a
  exact ⟨_,read (M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ nw)) (fun t u => ((a t).mp u).1) h,b⟩

theorem Arity.complete (e : Elementary M X Y j) (nm : M.Map N₁ M.omega Wr)
    (bk : LayerBook M j ρ D A W)
    (keys : M.Product M.omega (M.power (M.power I')) D) (old : M.Product M.omega κ I')
    (stock : M.Product M.omega ρ A) (tn : M.isTrans N) (sub : M.sub N X)
    (c : StageComplete M N κ ρ W) : StageComplete M N κ ρ K := by
  intro C u l cn un ln um lm g
  apply c C u l cn un ln um lm
  intro n nw
  obtain ⟨B,h,w⟩ := g n nw
  exact ⟨_,ar.recover nm e bk keys old stock (sub _ (tn _ cn _ (um.2 _ nw).1)) nw h,w⟩

end Derived
end IU13B1.Neeman
