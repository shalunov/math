import IU13BMountPolicyCodeSpanningGames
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
variable (ext : Extended M X α W Y j κ ρ E F H K l r T R P G f)
include ext

theorem Extended.cover_critical : M.sub (M.app W ρ) (M.app f (M.app W κ)) := by
  have h := ext.source
  have small := h.hierarchy.mono h.cut.1.1 (at_top _ _) h.below
  have ka := h.cut.1.1.1 _ h.below _ h.past
  have large := RankClock.Rule5.Unary.image_rank_covers h.cut h.hierarchy ka h.below
    h.elem (h.hierarchy.trans h.cut.1.1 (at_top _ _)) h.trans (fun _ b => b)
    (fun _ b => h.inside _ (small _ b)) h.jump
  have vk : M.mem (M.app W κ) (M.app W α) :=
    (h.hierarchy.2 _ (at_top _ _) _).mpr ⟨κ,ka,fun _ m => m⟩
  exact fun _ b => (ext.test _ vk _ b).mpr (large _ b)

theorem Extended.covered : M.sub (M.app W ρ) P := by
  have h := ext.source
  have ka := h.cut.1.1.1 _ h.below _ h.past
  have vk : M.mem (M.app W κ) (M.app W α) :=
    (h.hierarchy.2 _ (at_top _ _) _).mpr ⟨κ,ka,fun _ m => m⟩
  exact fun _ b => ext.plane.trans _ (ext.arrow.1.2 _ (ext.inside _ vk)).1 _ (ext.cover_critical _ b)

theorem Extended.cover_large (ax : M.mem A X) (big : M.sub (M.app W κ) A) :
    M.sub (M.app W ρ) (M.app f A) := by
  have h := ext.source
  have ka := h.cut.1.1.1 _ h.below _ h.past
  have vk : M.mem (M.app W κ) (M.app W α) :=
    (h.hierarchy.2 _ (at_top _ _) _).mpr ⟨κ,ka,fun _ m => m⟩
  have sub := (ext.arrow.sub_iff ext.plane.loc.trans ext.plane.trans (ext.inside _ vk) ax).mpr big
  exact fun _ b => sub _ (ext.cover_critical _ b)

end Derived
end IU13B1.Neeman
