import IU13BMountIssuer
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

theorem SourceTables.plane (t : SourceTables M Y κ ρ E F H K l r)
    (c : Carrier M Z κ ρ E F T R N G)
    (o : Local M Z) (bz : Bounds M Z) (k : M.mem κ Z)
    (y : Local M Y) (z : AgreeOn M Y Z κ L) (kl : M.sub κ L) :
    Plane M Z κ ρ E F H T R N G := by
  have stk := t.domains.stocks
  have rect := stk.rectangles o k y t.crit z kl t.boolean
  have dom := stk.domain o k z kl
  obtain ⟨_,_,_,cl⟩ := classes c.terms t.boolean rect dom (t.coordinates.agrees z kl) o bz k
  have ref := (c.identify cl).2
  exact ⟨c,t.boolean,rect,dom,o,bz,k,t.coordinates.full,
    fun _ _ a b => (ref _ _ a b).1,fun _ _ a b => (ref _ _ a b).2⟩

theorem Plane.window (m : Plane M Z κ ρ E F H T R N G)
    (b : M.mem L Z) (al : M.mem a ρ) (u : FixedImage M Z κ G a L B) :
    ∀ x, M.mem x B ↔ ∃ p, ShortRepresentative M κ L Z E ρ p ∧ M.app G p = x := by
  intro x
  constructor
  · intro hx
    obtain ⟨g,i,d,C,gz,ir,_,dk,mg,dc,ic,xg,low⟩ := m.from_fixed b u hx
    exact ⟨_,⟨g,i,d,C,gz,ir,⟨dk,LevyGraph.of_map
      ⟨mg.1,fun _ j => ⟨low _ j,(mg.2 _ j).2⟩⟩⟩,dc,ic,rfl⟩,xg⟩
  rintro ⟨_,⟨f,i,d,C,fz,ir,h,dc,ic,rfl⟩,rfl⟩
  have mg := h.2.map
  have mf : M.Map f d Z := ⟨mg.1,fun _ j => ⟨m.loc.trans _ b _ (mg.2 _ j).1,(mg.2 _ j).2⟩⟩
  exact m.into_fixed al u ⟨fz,ir,d,C,⟨h.1,LevyGraph.of_map mf⟩,dc,ic⟩ mf
    (fun _ j => (mg.2 _ j).1)
end IU13B1.Neeman
