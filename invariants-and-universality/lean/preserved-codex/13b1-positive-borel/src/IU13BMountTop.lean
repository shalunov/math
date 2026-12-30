import IU13BMountComparison
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}

variable {B φ σ ρ e α Γ N Y L : M.obj}

theorem Selected.lower_target
    (sel : Selected M P A e D ρ φ B σ j α H)
    (ra : M.mem ρ A) (src : History M N α H) (outer : Elementary M N P j)
    (ha : M.atPair H α A) (drop : M.mem ρ α) (low : M.atPair H ρ D)
    (r : RegularCut M Y φ L B) :
    M.sub B (M.app j A) ∧ M.mem φ (M.app j A) := by
  have rn := src.trans _ src.height _ drop
  have dn := edge_mem src.trans src.book low
  obtain ⟨_,_,_,_,_,_,_,_,v,f,_⟩ := sel.anchor
  have eq := (f _ ra).symm.trans v
  have q := elementary_atPair_image outer src.trans sel.stage.trans src.book rn dn low
  have l := (outer.mem_iff rn src.height).mpr drop
  rw [eq] at q l
  have z := sel.history.lower l
  have b := (sel.history.below (at_top _ _) sel.level l q).2
  refine ⟨fun x xb => b x (r.hist.common z r.top q x xb (sel.lower _ xb)),?_⟩
  rw [←eq]
  exact (outer.mem_iff rn (edge_mem src.trans src.book ha)).mpr ra
end IU13B1.Neeman
