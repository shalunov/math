import IU13BMountSupport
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

variable {β θ F' Y' X' f h' j' τ : M.obj}

/-- The same taller cut in the unshifted issuer suffices for both the
chart computation and the return of an enumerated successor hull. -/
theorem Lifted.landing
    (m : Lifted M Q σ κ ρ E F H l r T R P G)
    (q : Stocked M Q) (x : Stocked M X)
    (issuer : Elementary M Y X σ) (ty : M.isTrans Y) (wr : M.mem M.omega ρ)
    (t : SourceTables M Y κ ρ E F H K l r)
    (w : IssuerChart M Y κ L ρ E F G₀ V I B)
    (same : AgreeOn M X Q (M.app σ κ) (M.app σ L))
    (cut : RegularCut M Y α U L) (wa : M.mem M.omega α) (sy : M.mem (M.succ α) Y)
    (kl : M.mem κ L) (lq : M.mem (M.app σ L) Q)
    (room : RegularCut M Y β J C) (wb : M.mem M.omega β) (sb : M.mem (M.succ β) Y)
    (cf : NoCofinalMap M Y V β)
    (selected : Anchored M P A e D ρ (M.app σ ρ) (M.app σ D) σ j θ W)
    (next : Next M (M.app j A) (M.app σ D) (M.app σ ρ) F' Y' X' j' A s e D ρ σ)
    (fp : M.mem f P) (mf : M.Map f (M.app σ ρ) Y') (of' : M.Onto f (M.app σ ρ) Y') :
    M.mem X' X := by
  obtain ⟨r',w'⟩ := regular_image room wb issuer x.trans sb
  have y := x.toLocal.down issuer ty (ty _ t.supp _ wr)
  have k := cut.hist.transitive (at_top _ _) cut.top _ kl
  have small := w.terms.shifted_small y t.crit k w.vy t.supp t.coordinates.full cf
    room.hist.height issuer x.trans
  exact m.return_hull q x issuer ty wr t w same cut wa sy kl lq r' w' small selected next fp mf of'
end IU13B1.Neeman
