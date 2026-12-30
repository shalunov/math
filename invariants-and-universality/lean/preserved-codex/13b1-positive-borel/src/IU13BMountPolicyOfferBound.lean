import IU13BMountPolicyLevyEnumeration
import IU13BMountPolicyRankOffers
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000
open IU16410.CohenRealization IU13B1.RankClock
variable {ρ D₀ ξ θ η : M.obj} {𝒢 : Set M.obj}
variable (inc : Inaccessible M δ) (lev : levels M δ W) (mρ : M.Map ρ δ (M.app W δ))
include inc lev mρ

theorem earlier_bound (pm : M.Map p n δ) (nw : M.mem n M.omega) :
    ∃ b, M.mem b δ ∧ ∀ i, M.mem i n → M.mem (M.app ρ (M.app p i)) (M.app W b) := by
  obtain ⟨_,table⟩ := lev.1
  obtain ⟨R,s⟩ := M.relate n δ (push p (push ρ (M.env W)))
    (fun u => ∃ x y z, M.atPair (u 2) (u 0) x ∧ M.atPair (u 3) x y ∧
      M.atPair (u 4) (u 1) z ∧ M.mem y z) (by sets16410)
  change M.Rel n δ R (fun i k => ∃ x y z, M.atPair p i x ∧ M.atPair ρ x y ∧
    M.atPair W k z ∧ M.mem y z) at s
  obtain ⟨F,fm,t⟩ := select s fun i iw => by
    obtain ⟨ad,pa⟩ := pm.2 _ iw
    obtain ⟨yw,ay⟩ := mρ.2 _ ad
    obtain ⟨j,jd,v⟩ := (lev.2 _ (at_top _ _) _).mp yw
    obtain ⟨k,kd,jk⟩ := larger (show M.InfiniteCard δ from ⟨inc.1,.inr inc.2.1⟩) jd
    exact ⟨k,kd,_,_,_,pa,ay,(table.2 _ (below_top kd)).2,
      (lev.2 _ (below_top kd) _).mpr ⟨j,jk,v⟩⟩
  have nd := inc.1.1.1 _ inc.2.1 _ nw
  obtain ⟨b,bd,u⟩ := small_bound inc ⟨_,nd,M.refl_bound _⟩ fm
  refine ⟨b,bd,?_⟩
  intro i iw
  obtain ⟨x,y,z,a,c,d,v⟩ := t _ iw
  rw [map_at pm a,map_at mρ c]
  exact lev.mono inc.1.1 (below_top bd) (u i iw) _ (by rw [map_at table d]; exact v)

end Policies
end Arena
end IU13B1.Neeman
