import IU13BMountRelativeLocal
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

variable {τ : M.obj}

/-- The marked inner map is the map from the native branch. No local
choice, powers, or list closure on the cut are supplied here. -/
theorem Anchored.next (sel : Anchored M P A e D ρ (M.app σ ρ) (M.app σ D) σ j α U)
    (src : RegularCut M N α U A) (outer : Elementary M N P j)
    (sn : M.mem (M.succ α) N) (drop : M.mem ρ α) (low : M.atPair U ρ D)
    (prior : Stocked M X) (issuer : Elementary M Y X σ)
    (old : RegularCut M Y ρ J D) (wr : M.mem M.omega ρ) (sy : M.mem (M.succ ρ) Y)
    (m : M.Map τ D (M.app σ D)) (ts : M.sub τ σ)
    (fp : M.mem F P) (f : Elementary M A (M.app j A) F) (tf : M.sub τ F)
    (point : M.app F ρ = M.app σ ρ) :
    ∃ V B g s, Next M (M.app j A) (M.app σ D) (M.app σ ρ) F V B g A s e D ρ σ := by
  have wa := src.hist.ord.1 _ drop _ wr
  have wn := src.hist.trans _ src.hist.height _ wa
  have h := sel.stage.toLocal.down outer src.hist.trans wn
  have a := src.relative_local h wa
  obtain ⟨r,w⟩ := regular_image old wr issuer prior.trans sy
  exact sel.toSelected.after_copy src outer sn drop low wr sel.height a prior.toStage r w
    sel.closed.lists m ts issuer.1 fp f tf point
end IU13B1.Neeman
