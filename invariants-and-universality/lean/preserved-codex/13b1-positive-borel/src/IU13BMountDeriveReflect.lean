import IU13BMountDeriveMeet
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
variable (w₀ : Kit M X Y j κ ρ I J D A E F H)
include w₀

theorem Kit.reflect (fix : ∀ n, M.mem n M.omega → M.app j n = n)
    (keys : M.Product M.omega (M.power (M.power I')) D') (bk : LayerBook M j ρ D' A' K)
    (ux : M.mem u X) (cx : M.mem C X) (ly : M.mem l Y)
    (mu : M.Map u M.omega C) (ml : M.Map l M.omega ρ)
    (lift : ∀ n, M.mem n M.omega → ∃ B, M.atPair K (M.ordered n (M.app u n)) B ∧ PrefixIn M ρ l n B) :
    ∃ v, M.mem v X ∧ M.Map v M.omega κ ∧ ∀ n, M.mem n M.omega → PrefixIn M κ v n (M.app u n) := by
  have tx := w₀.core.trans
  have e := w₀.elem
  have ty := w₀.trans
  have up {b f} (m : M.Map f b ρ) : M.Map f b (M.app j κ) :=
    ⟨m.1,fun z hz => ⟨w₀.below _ (m.2 _ hz).1,(m.2 _ hz).2⟩⟩
  have r := elementary_literal_map_image e tx ty w₀.core.nat cx ux mu
  rw [image_omega e tx ty w₀.core.nat] at r
  refine (realize_iff w₀.core w₀.crit ux cx mu).mp
    ((meet_transfer e w₀.core ty w₀.crit ux).mpr
      ((realize_iff (w₀.core.up e ty) (e.1.2 _ w₀.crit).1 (e.1.2 _ ux).1 (e.1.2 _ cx).1 r).mpr
        ⟨l,ly,up ml,?_⟩))
  intro n nw
  obtain ⟨B,h,t,t₀,t₁,t₂⟩ := lift n nw
  have eq := elementary_atPair_image e tx ty ux (tx _ w₀.core.nat _ nw)
    (tx _ cx _ (mu.2 _ nw).1) (mu.2 _ nw).2
  rw [fix _ nw] at eq
  rw [map_at r eq]
  exact ⟨t,up t₀,t₁,(((bk.read e keys h).2 _).mp t₂).2⟩

theorem Kit.complete (fix : ∀ n, M.mem n M.omega → M.app j n = n)
    (keys : M.Product M.omega (M.power (M.power I')) D') (bk : LayerBook M j ρ D' A' K)
    (nx : M.sub N X) (lists : HasLists M Y ρ) (v : HasLists M N κ) :
    StageComplete M N κ ρ K := by
  intro C u l cn un _ mu ml lift
  obtain ⟨b,_,m,q⟩ := w₀.reflect fix keys bk (nx _ un) (nx _ cn) (lists l ml) mu ml lift
  exact ⟨b,v b m,m,q⟩

end Derived
end IU13B1.Neeman
