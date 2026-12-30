import IU13BMountReturn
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

variable {β : M.obj}

/-- The upper bound on the constant image now follows from an internal
cofinality test on the set of representatives, without using its values. -/
theorem SourceTables.cofinal_chart (t : SourceTables M Y κ ρ E F H K l r)
    (c : Carrier M Z κ ρ E F T R N G)
    (o : Local M Z) (bz : Bounds M Z) (k : M.mem κ Z) (b : M.mem L Z)
    (y : Local M Y) (byd : Bounds M Y) (ly : M.mem L Y) (tr : M.isTrans L)
    (z : AgreeOn M Y Z κ L) (kl : M.sub κ L)
    (al : M.mem a ρ) (u : FixedImage M Z κ G a L B)
    (room : RegularCut M Y β J C) (wb : M.mem M.omega β)
    (small : ∀ V, LowTerms M Y κ L ρ E V → NoCofinalMap M Y V β) :
    ∃ V I, IssuerChart M Y κ L ρ E F G V I B := by
  obtain ⟨V,vy,w⟩ := y.bounded_chart byd t.crit ly t.supp t.unary kl
  have w' := agrees_chart w z
  have sub := low_sub c.terms w' (o.trans _ b)
  obtain ⟨μ,my,m⟩ := y.edges t.binary vy
  have p := t.plane c o bz k y z kl
  have h := c.bounded o k b tr p.rect w' (fun _ a => (c.map.2 _ (sub _ a)).1) m
  have bd := h.rebound y byd my vy room wb (small _ w)
  apply t.exact_chart c o bz k b y byd ly tr z kl al u room.inner
  intro x xb
  obtain ⟨s,a,rfl⟩ := (p.window b al u _).mp xb
  exact (bd.total _ ((w' _).mpr a)).2
end IU13B1.Neeman
