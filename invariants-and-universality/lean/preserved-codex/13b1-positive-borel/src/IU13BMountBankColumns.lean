import IU13BMountBankSlice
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

theorem map_image (dz : M.mem D Z) (fz : M.mem f Z) (mf : M.Map f D Z) :
    M.Map (M.app π f) (M.app π D) Q := by
  obtain ⟨B,bz,fb,tr⟩ := d.bz _ fz
  have m : M.Map f D B := ⟨mf.1,fun _ i =>
    ⟨edge_mem tr fb (mf.2 _ i).2,(mf.2 _ i).2⟩⟩
  have u := elementary_literal_map_image d.pred d.fromSource.trans d.toSource.trans dz bz fz m
  exact ⟨u.1,fun _ i => ⟨d.toSource.trans _ (d.pred.1.2 _ bz).1 _ (u.2 _ i).1,(u.2 _ i).2⟩⟩

theorem columns_image (nw : M.mem n M.omega) (c : Columns M Z κ n C) :
    Columns M Q (M.app σ κ) n (M.app π C) ∧ ∀ i, M.mem i n →
      M.app (M.app π C) i = M.app π (M.app C i) := by
  have cz := d.fromSource.rows _ nw _ c.family
  have v := d.map_image (d.fromSource.trans _ d.fromSource.nat _ nw) cz c.family
  rw [Bank.fix_nat d.fromSource d.toSource d.pred nw] at v
  have at_i i (hi : M.mem i n) : M.app (M.app π C) i = M.app π (M.app C i) := by
    have z := d.pred.atPair d.fromSource.trans d.toSource.trans cz (c.family.2 _ hi).2
    rw [Bank.fix_nat d.fromSource d.toSource d.pred (M.omega_ord.1 _ nw _ hi)] at z
    exact map_at v z
  refine ⟨⟨v,?_⟩,at_i⟩
  intro i hi
  rw [at_i _ hi,← d.fix _ d.kl]
  exact d.map_image (d.common _ d.kl) (c.family.2 _ hi).1 (c.functions _ hi)

end Transfer
end IU13B1.Neeman
