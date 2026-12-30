import IU13BMountNativeMove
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

theorem Transfer.fixed (d : Transfer M Y X Z Q π σ κ ρ E F θ J L)
    (xz : M.mem x Z) (fz : M.mem f Z) (m : M.Map f κ Z)
    (eq : ∀ i, M.mem i κ → M.atPair f i x) :
    M.Map (M.app π f) (M.app σ κ) Q ∧
    ∀ i, M.mem i (M.app σ κ) → M.atPair (M.app π f) i (M.app π x) := by
  have kz := d.common _ d.kl
  obtain ⟨C,cz,fc,tr⟩ := d.bz _ fz
  have a : M.Map f κ C := ⟨m.1,fun _ i =>
    ⟨edge_mem tr fc (m.2 _ i).2,(m.2 _ i).2⟩⟩
  have g := elementary_literal_map_image d.pred d.fromSource.trans d.toSource.trans kz cz fz a
  have r := d.pred.transfer3 (((member M 3 0).imp
    (graphIn_adm M 1 3 2 (by decide) (by decide) (by decide))).all 3) kz fz xz
  have h : ∀ i, M.mem i Q → M.mem i (M.app π κ) → graphIn M Q (M.app π f) i (M.app π x) :=
    r.mp fun i iz e => (graphIn_iff d.fromSource.trans fz iz xz).mpr (eq i e)
  rw [←d.fix _ d.kl]
  refine ⟨⟨g.1,fun _ i => ⟨d.toSource.trans _ (d.pred.1.2 _ cz).1 _ (g.2 _ i).1,(g.2 _ i).2⟩⟩,?_⟩
  intro i a'
  have iq := d.toSource.trans _ (d.pred.1.2 _ kz).1 _ a'
  exact (graphIn_iff d.toSource.trans (d.pred.1.2 _ fz).1 iq (d.pred.1.2 _ xz).1).mp (h _ iq a')

theorem Plane.constant_unique (p : Plane M Q κ Λ E F H T R P G)
    {a' : M.obj} (al : M.mem a Λ) (bl : M.mem a' Λ)
    (u : FixedImage M Q κ G a x y) (v : FixedImage M Q κ G a' x z) : y = z := by
  obtain ⟨f,fq,m,r,_,rfl,h⟩ := u
  obtain ⟨g,gq,n,s,_,rfl,k⟩ := v
  have l := triple_in al bl bl
  obtain ⟨row,w,e⟩ := p.cube.realize (p.atomic l 0 1 (p.total fq m al) (p.total gq n bl) true) l
  rw [←map_at p.map h,←map_at p.map k]
  exact e.mpr ((map_at m (r _ (w 0))).trans (map_at n (s _ (w 1))).symm)
end IU13B1.Neeman
