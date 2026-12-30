import IU13BMountWindow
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

/-- Identify the range with the one fixed constant image, before shifting. -/
theorem SourceTables.exact_chart (t : SourceTables M Y κ ρ E F H K l r)
    (c : Carrier M Z κ ρ E F T R N G)
    (o : Local M Z) (bz : Bounds M Z) (k : M.mem κ Z) (b : M.mem L Z)
    (y : Local M Y) (byd : Bounds M Y) (ly : M.mem L Y) (tr : M.isTrans L)
    (z : AgreeOn M Y Z κ L) (kl : M.sub κ L)
    (al : M.mem a ρ) (u : FixedImage M Z κ G a L B)
    (jy : M.mem J Y) (bound : M.sub B J) :
    ∃ V I, IssuerChart M Y κ L ρ E F G V I B := by
  have eq := (t.plane c o bz k y z kl).window b al u
  obtain ⟨V,I,C,d⟩ := t.chart c o bz k b y byd ly tr z kl jy
    (fun p h => bound _ ((eq _).mpr ⟨_,h,rfl⟩))
  have w := agrees_chart d.terms z
  have cb : C = B := by
    apply M.laws.ext
    intro x
    rw [eq]
    constructor
    · intro xc
      obtain ⟨p,pv,rfl⟩ := d.onto x xc
      exact ⟨p,(w _).mp pv,d.agrees p pv⟩
    rintro ⟨p,h,rfl⟩
    have v := (w _).mpr h
    rw [d.agrees _ v]
    exact (d.map.2 _ v).1
  exact ⟨V,I,cb ▸ d⟩

theorem IssuerChart.restricts (w : IssuerChart M Y κ L ρ E F G V I B)
    (c : Carrier M Z κ ρ E F T R N G) (z : AgreeOn M Y Z κ L) (s : M.sub L Z)
    (p : M.obj) (x : M.obj) (e : M.atPair I p x) : M.atPair G p x := by
  have pv := (pair_domain w.map e).1
  have pt := low_sub c.terms (agrees_chart w.terms z) s _ pv
  have val := (w.agrees _ pv).trans (map_at w.map e)
  exact val ▸ (c.map.2 _ pt).2
end IU13B1.Neeman
