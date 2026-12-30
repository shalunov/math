import IU13BMountDeriveRankAgreement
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
variable (h₀ : RankIssuer M α W Y j κ ρ E F H K l r)
include h₀

theorem RankIssuer.inner :
    ∃ T R P G f c, ShortIssuer M (M.app W α) Y j W κ ρ E F H T R P G f c := by
  have ka := h₀.cut.1.1.1 _ h₀.below _ h₀.past
  obtain ⟨T,R,P,G,f,plane,el,co⟩ := h₀.extend h₀.cut.2.2.1 h₀.hierarchy (fun _ h => h) ka
  obtain ⟨I,J,D,A,kit⟩ := h₀.finite.kit
  obtain ⟨c,fac⟩ := kit.factor plane
  have big := h₀.hierarchy.mono h₀.cut.1.1 (at_top _ _) h₀.below
  have covered := kit.cover plane fac h₀.cut h₀.hierarchy h₀.strong ka h₀.below h₀.regular
    (fun _ h => h) (fun _ h => h₀.inside _ (big _ h)) h₀.jump
  obtain ⟨su,fix⟩ := fac.fixes plane.trans (h₀.hierarchy.trans h₀.cut.1.1 (below_top h₀.below)) covered
  exact ⟨T,R,P,G,f,c,plane,el,co,fac,fun _ h => kit.square plane fac co h₀.regular.2.1 h,su,fix⟩

end Derived
end IU13B1.Neeman
