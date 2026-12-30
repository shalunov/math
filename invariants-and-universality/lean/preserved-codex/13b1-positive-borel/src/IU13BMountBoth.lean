import IU13BMountExactChart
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
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

/-- Construct the two sides before any comparison map or inner branch is used. -/
theorem both_carriers
    (t : SourceTables M Y κ ρ E F H K l r)
    (c : Carrier M Z κ ρ E F T₀ R₀ N G₀)
    (q : Stocked M Q) (x : Stocked M X)
    (pred : Elementary M Z Q π) (tz : M.isTrans Z) (wz : M.mem M.omega Z)
    (issuer : Elementary M Y X σ) (old : RegularCut M Y ρ J D) (wr : M.mem M.omega ρ)
    (ly : M.mem L Y) (tr : M.isTrans L) (kl : M.mem κ L)
    (lz : M.mem L Z) (ls : M.app π L = M.app σ L) (ks : M.app π κ = M.app σ κ)
    (z : AgreeOn M Y Z κ L)
    (same : AgreeOn M X Q (M.app σ κ) (M.app σ L))
    (ar : M.mem a ρ) (u : FixedImage M Z κ G₀ a L B)
    (wy : M.mem W Y) (bound : M.sub B W) :
    ∃ V I T R P G, IssuerChart M Y κ L ρ E F G₀ V I B ∧
      Lifted M Q σ κ ρ E F H l r T R P G ∧
      M.mem (M.app σ κ) Q ∧ M.mem (M.app σ L) Q := by
  have ty := old.hist.trans
  have wy' := ty _ t.supp _ wr
  have y := x.toLocal.down issuer ty wy'
  have o := q.toLocal.down pred tz wz
  have by' := (bounds_transfer issuer ty x.trans wy').mpr x.bounds
  have bz := (bounds_transfer pred tz q.trans wz).mpr q.bounds
  have kz := tz _ lz _ kl
  have kq := ks ▸ (pred.1.2 _ kz).1
  have lq := ls ▸ (pred.1.2 _ lz).1
  obtain ⟨V,I,w⟩ := t.exact_chart c o bz kz lz y by' ly tr z (tr _ kl) ar u wy bound
  have sub := issuer.map_trans x.trans ly tr _ ((issuer.mem_iff t.crit ly).mpr kl)
  obtain ⟨T,R,P,G,C⟩ := t.lift q x ty issuer wr kq same sub
  exact ⟨V,I,T,R,P,G,w,C,kq,lq⟩
end IU13B1.Neeman
