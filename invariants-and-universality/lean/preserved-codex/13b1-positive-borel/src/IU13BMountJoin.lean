import IU13BMountBoth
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

structure Anchored (M : ZFCModel.{0}) (P A e D ρ φ B σ j α U : M.obj) : Prop extends
    Selected M P A e D ρ φ B σ j α U where
  closed : Stocked M P
  incl : M.sub A P
  mark : M.mem D A
  height : M.mem ρ A
  image : M.mem φ P

theorem join_copy
    (t : SourceTables M Y κ ρ E F H K l r)
    (c : Carrier M Z κ ρ E F T₀ R₀ N G₀)
    (q : Stocked M Q) (x : Stocked M X)
    (pred : Elementary M Z Q π) (tz : M.isTrans Z) (wz : M.mem M.omega Z)
    (issuer : Elementary M Y X σ) (old : RegularCut M Y ρ J D) (wr : M.mem M.omega ρ)
    (ly : M.mem L Y) (tr : M.isTrans L)
    (lz : M.mem L Z)
    (z : AgreeOn M Y Z κ L)
    (same : AgreeOn M X Q (M.app σ κ) (M.app σ L))

    (sx : M.mem σ X) (sy : M.mem (M.succ ρ) Y)
    (ultra : Elementary M Z N i) (src : RegularCut M N α U A)
    (sn : M.mem (M.succ α) N) (drop : M.mem ρ α) (low : M.atPair U ρ D)
    (me : M.Map e M.omega A) (onto : M.Onto e M.omega A)
    (db : M.sub D B) (rb : M.mem ρ B)
    (agree : ∀ f d, M.mem f Y → PartialFunctionOn M κ L f d → M.app π f = M.app σ f)
    (w : IssuerChart M Y κ L ρ E F G₀ V I B)
    (m : Lifted M Q σ κ ρ E F H l r T R P G)
    (kq : M.mem (M.app σ κ) Q) (lq : M.mem (M.app σ L) Q)
    (outer : Elementary M N P j)
    (copy : ∀ f b x, M.mem f Z → M.mem b ρ → M.atPair G₀ (M.ordered f b) x →
      M.atPair G (M.ordered (M.app π f) (M.app σ b)) (M.app j x)) :
    Anchored M P A e D ρ (M.app σ ρ) (M.app σ D) σ j α U := by
  have old_agree f d (fy : M.mem f Y) (p : PartialFunctionOn M κ L f d) :
      M.mem f Z ∧ M.app π f = M.app σ f := by
    refine ⟨(z f ?_).mp fy,agree _ _ fy p⟩
    intro s sf
    obtain ⟨i,h,rfl⟩ := p.2.map.1 _ sf
    exact ⟨_,_,p.1 _ h,(p.2.map.2 _ h).1,rfl⟩
  obtain ⟨sel,inc,da,ra,ph⟩ := selected_issuer_anchor m.toShifted q.toLocal x.toStage
    pred tz wz ultra outer issuer sx old wr sy src.hist src.top sn drop low me onto m.rect
    kq lq t.crit ly tr t.unary w.terms same w.vy w.by' t.binary w.iy w.map w.onto w.trans
    w.read db rb old_agree (fun f b y fz br h => copy f b y fz br
      (w.restricts c z (tz _ lz) _ _ h))
  obtain ⟨bp,cp⟩ := m.toShifted.countably_closed m.boolean m.normal m.rect m.domain m.codes
    kq q.toLocal q.bounds q.lists x.lists x.toFragment issuer old wr sy sel pred tz wz ultra
    src.hist.trans outer
  exact ⟨sel,⟨sel.stage,bp,cp⟩,inc,da,ra,ph⟩
end IU13B1.Neeman
