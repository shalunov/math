import IU13BMountSizeBound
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

/-- Transfer the original enumeration of the common lower stock into
the copied ultrapower. Its ordinal is the actual shifted support. -/
theorem Lifted.enumeration
    (m : Lifted M Q σ κ ρ E F H l r T R P G)
    (q : Stocked M Q) (x : Stocked M X)
    (issuer : Elementary M Y X σ) (ty : M.isTrans Y) (wr : M.mem M.omega ρ)
    (t : SourceTables M Y κ ρ E F H K l r)
    (w : IssuerChart M Y κ L ρ E F G₀ V I B)
    (same : AgreeOn M X Q (M.app σ κ) (M.app σ L))
    (cut : RegularCut M Y α U L)
    (kl : M.mem κ L) (lq : M.mem (M.app σ L) Q)
    (db : M.mem D B) (eb : M.mem e B) (map : M.Map e ρ D) (onto : M.Onto e ρ D) :
    M.mem (M.app σ D) P ∧ M.mem (M.app σ e) P ∧
      M.Map (M.app σ e) (M.app σ ρ) (M.app σ D) ∧ M.Onto (M.app σ e) (M.app σ ρ) (M.app σ D) := by
  have y := x.toLocal.down issuer ty (ty _ t.supp _ wr)
  have kk := (issuer.mem_iff t.crit cut.inner).mpr kl
  have kq := q.trans _ lq _ kk
  have ch := agrees_chart
    (image_chart issuer y.toFiniteCore x.trans t.crit cut.inner t.supp t.unary w.vy w.terms) same
  have tr := issuer.map_trans x.trans cut.inner (cut.hist.transitive (at_top _ _) cut.top)
  obtain ⟨_,sub⟩ := copied_window m.toCarrier m.rect q.toLocal kq lq tr ch issuer y.toFiniteCore x.trans
    w.vy w.by' t.binary w.iy w.map w.onto w.trans w.read
  have dy := y.trans _ w.by' _ db
  have ey := y.trans _ w.by' _ eb
  exact ⟨sub _ ((issuer.mem_iff dy w.by').mpr db),sub _ ((issuer.mem_iff ey w.by').mpr eb),
    map_onto_image issuer ty x.trans t.supp dy ey map onto⟩
end IU13B1.Neeman
