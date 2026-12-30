import IU13BMountRelativeStock
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

namespace RegularCut
variable (r : RegularCut M X α H A)
include r

/-- Choice for tests interpreted over the actual cut. The ambient stage
uses a set of satisfying rows as its parameter. -/
theorem local_choice (h : Local M X) : LocalChoice M A := by
  have sub := h.trans _ r.inner
  have ta := r.hist.transitive (at_top _ _) r.top
  intro w hw d da b ba p pa hit
  obtain ⟨S,sx,test⟩ := h.read_inside r.inner hw pa
  obtain ⟨a,rows⟩ := h.rowIndex sx (sub _ pa)
  have useRows i y (u : M.mem i d) (v : M.mem y b) :
      ReadRows M X (RowIndex M S p) i y ↔ w A p i y := by
    have ia := ta _ da _ u
    have ya := ta _ ba _ v
    exact (rows _ _ (sub _ ia) (sub _ ya)).trans (test _ _ ia ya)
  obtain ⟨f,fx,m,rw'⟩ := h.choice _ (readRows_adm M) _ (sub _ da) _ (sub _ ba) _ a (by
    intro i u
    obtain ⟨y,v,z⟩ := hit _ u
    exact ⟨_,v,(useRows i y u v).mpr z⟩)
  obtain ⟨i,k,B,b',l⟩ := r.map_level h.toFragment da ba
  exact ⟨f,(r.hist.below (at_top _ _) r.top k b').2 _ (l f fx m),m,
    fun i u => (useRows i _ u (m.2 _ u).1).mp (rw' _ u)⟩

theorem relative_local (h : Local M X) (w : M.mem M.omega α) : Local M A :=
  ⟨⟨r.stock h w,r.local_choice h⟩,r.trims h⟩
end RegularCut
end IU13B1.Neeman
