import IU13BMountDeriveInnerPlane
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

open Arena.Policies.NodeCode
structure Extended (M : ZFCModel.{0}) (X α W Y j κ ρ E F H K l r T R P G f : M.obj) : Prop where
  source : RankIssuer M α W Y j κ ρ E F H K l r
  inside : M.sub (M.app W α) X
  plane : Plane M X κ ρ E F H T R P G
  arrow : Elementary M X P f
  constants : Constants M X κ G M.omega P f
  fixes : ∀ i, M.mem i κ → M.app f i = i
  jump : M.sub ρ (M.app f κ)
  small : ∃ T' R' P' G' f' c, ShortIssuer M (M.app W α) Y j W κ ρ E F H T' R' P' G' f' c ∧
    ∀ x, M.mem x (M.app W α) → M.app f' x = M.app f x
  test : ∀ x, M.mem x (M.app W α) → ∀ y, M.mem y (M.app W ρ) →
    (M.mem y (M.app f x) ↔ M.mem y (M.app j x))

variable (h₀ : RankIssuer M α W Y j κ ρ E F H K l r)
include h₀

theorem RankIssuer.outer (cf : M.Cofinality θ θ) (levels' : levels M θ V)
    (inc : M.sub (M.app W α) (M.app V θ)) (kt : M.mem κ θ) :
    ∃ T R P G f, Extended M (M.app V θ) α W Y j κ ρ E F H K l r T R P G f := by
  obtain ⟨T,R,P,G,f,m,el,co⟩ := h₀.extend cf levels' inc kt
  obtain ⟨T',R',P',G',f',c,s⟩ := h₀.inner
  have same x (xx : M.mem x (M.app W α)) :=
    h₀.common s.plane m s.arrow el s.constants co inc xx
  obtain ⟨_,_,_,_,kit⟩ := h₀.finite.kit
  obtain ⟨fixed,mv⟩ := s.critical h₀.cut h₀.hierarchy h₀.below h₀.past
    (fun _ h => h) h₀.fixed kit.below
  refine ⟨T,R,P,G,f,h₀,inc,m,el,co,?_,?_,⟨T',R',P',G',f',c,s,same⟩,?_⟩
  · intro i ik
    exact (same _ (s.plane.loc.trans _ h₀.tables.crit _ ik)).symm.trans (fixed _ ik)
  · rwa [←same _ h₀.tables.crit]
  intro x xx y yr
  rw [←same _ xx]
  exact s.reflect xx yr

end Derived
end IU13B1.Neeman
