import IU13BMountBankColumns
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

namespace Transfer
open Los
variable {D₀ D' C₀ C' S₀ S' I₀ I' U₀ U' V₀ V' : M.obj}
variable (d : Transfer M Y X Z Q π σ κ ρ E F θ J L)
include d

theorem seed_image (nw : M.mem n M.omega) (c : Columns M Z κ n C)
    (u : OnTerms M Z N P ρ π σ G₀ G j)
    (ms : M.Map s n N) (mt : M.Map t n P) (eq : ∀ i, M.mem i n → M.app t i = M.app j (M.app s i))
    (ar : M.mem a ρ) (s₀ : SeedAt M C G₀ a s) :
    SeedAt M (M.app π C) G (M.app σ a) t := by
  obtain ⟨c',z⟩ := d.columns_image nw c
  intro i f x h k
  have hi := (pair_domain mt k).1
  obtain ⟨_,rfl,w⟩ := s₀ _ _ _ (c.family.2 _ hi).2 (ms.2 _ hi).2
  rw [←map_at c'.family h,z _ hi,←map_at mt k,eq _ hi]
  exact ⟨_,rfl,u.read _ _ _ (c.family.2 _ hi).1 ar w⟩

theorem match_slice (nw : M.mem n M.omega) (c : Columns M Z κ n C)
    (cutZ : RegularCut M Z θ H' L) (r : Issued M Y κ ρ E F)
    (lz : codes M n Z U₀) (rq : codes M n Q U')
    (gen : ∀ H, Closed M n Z Q U₀ U' H → M.atPair H D₀ D')
    (left : TruthSlice M Z κ n C D₀ S₀) (e₀ : M.atPair E S₀ I₀)
    (right : TruthSlice M Q (M.app σ κ) n (M.app π C) D' S')
    (e' : M.atPair (M.app σ E) S' I') (ar : M.mem a ρ) :
    M.mem a I₀ ↔ M.mem (M.app σ a) I' := by
  have m := Bank.carry_slice d.fromSource d.toSource d.pred nw lz rq gen
    (d.fromSource.rows _ nw _ c.family) (d.common _ d.kl) left
  rw [d.fix _ d.kl,d.fix _ (cutZ.downward left.1 d.kl left.2.1)] at m
  have a₀ := Bank.unique d.toSource nw (d.columns_image nw c).1 m right
  have w := d.issuer.atPair d.fromIssuer.trans d.toIssuer.trans d.first e₀
  rw [a₀] at w
  obtain ⟨_,_,_,_,f⟩ := (r.image d.fromIssuer d.issuer d.toIssuer.trans
    (d.fromIssuer.trans _ d.cut.inner _ d.kl) d.r d.first d.second).1
  rw [←map_at f e',map_at f w]
  exact (d.issuer.mem_iff (d.fromIssuer.trans _ d.r _ ar)
    (edge_mem d.fromIssuer.trans d.first e₀)).symm

end Transfer
end IU13B1.Neeman
