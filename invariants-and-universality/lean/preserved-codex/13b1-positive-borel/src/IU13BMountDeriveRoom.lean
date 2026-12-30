import IU13BMountDeriveReflect
import FragRegular
import RelayExtenderCutoffNative
import RelayExtenderRankRosterNative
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

open IU16410.ZFCModel.Bank13B2

theorem regular_room (o : M.Ordinal θ) : ∃ γ, M.Cofinality γ γ ∧ M.mem θ γ := by
  obtain ⟨k,γ,H,h,m,_⟩ := IU13B2.Dyadic.Fragment.universe_above M θ
  refine ⟨γ,h.cofinality,?_⟩
  rcases ord_compare o h.cofinality.1.1 with s | d
  · obtain ⟨T,tr,θT,b⟩ := (h.member _).mp m
    exact (h.boundary.above (ZFCModel.trans (sub_bound (fun _ a => tr _ θT _ (s _ a))) b)).elim
  exact d

theorem ext_lists (a : Inaccessible M δ) (o : M.Ordinal θ)
    (v : levels M θ R) (d : M.mem δ θ) (r : M.mem ρ δ) (w : M.mem M.omega ρ)
    (inside : M.sub (M.app R (supportCutoff ρ)) Y) : HasLists M Y ρ := by
  have cut := inaccessible_no_last_rank a _ (inaccessible_no_last_rank a _ (inaccessible_no_last_rank a _ r))
  have wo : M.sub M.omega ρ := (ord_mem a.1.1 r).1 _ w
  exact fun _ h => inside _ (tuple_in_support_cutoff v o (below_top (o.1 _ d _ cut)) wo h)

theorem book_inside (a : Inaccessible M δ) (v : levels M δ W)
    (d : M.mem D (M.app W δ)) (z : M.mem A (M.app W δ))
    (bk : LayerBook M j ρ D A K) : M.mem K (M.app W δ) := by
  obtain ⟨B,b⟩ := M.cartesian D (M.power (M.power A))
  exact rank_subset_mem v
    (limit_rank_product_object a v d (rank_power_mem a v (rank_power_mem a v z)) b)
    (fun _ t => (b _).mpr (bk.1 _ t))

end Derived
end IU13B1.Neeman
