import IU13BMountTruthRule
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

namespace Calculus
open HullCode
variable {f h b c d t' I' T' : M.obj}

theorem finite_parameters (p : FiniteCore M P) (sp : M.mem S P) :
    M.mem (Parameters M S) P :=
  p.ordered sp (p.ordered (p.trans _ p.nat _ (num_mem M 0)) (p.trans _ p.nat _ (num_mem M 1)))

theorem Words.decode (w : Words M P A S) (p : Local M P) (ap : M.mem A P)
    (bp : M.mem b P) (sp : M.mem s P) (yp : M.mem y P)
    (r : TruthRule M P (Parameters M S) b s y) :
    ∃ n i j h E, M.mem n M.omega ∧ b = Label M n i j h ∧ y = M.ordered n E ∧
      M.mem E P ∧ M.sub E (M.app S n) ∧ Step M n A (M.app S n) i j h s E := by
  obtain ⟨_,S',_,a,o,_,z,_,w',o',n,np,V,v,g,E,e,u,t,c,l,u',i,ip,d,dp,od,j,jp,h,hp,oh,r'⟩ := r
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M)
    ((ordered_in_iff p.trans (finite_parameters p.toFiniteCore w.inside) S' a).mp o)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff p.trans a z w').mp o')
  have q := (graphIn_iff p.trans w.inside np v).mp g
  obtain ⟨nw,codes'⟩ := w.edge q
  have sy := (ordered_in_iff p.trans yp np e).mp u
  have sb := (ordered_in_iff p.trans bp np l).mp u'
  rw [(ordered_in_iff p.trans l ip dp).mp od,(ordered_in_iff p.trans dp jp hp).mp oh] at sb
  obtain ⟨_,m⟩ := w.table
  refine ⟨n,i,j,h,E,nw,sb,sy,e,?_⟩
  rw [map_at m q]
  exact ⟨(sub_iff p.trans e).mp t,(step_iff p.toFiniteCore ap v e sp nw codes').mp r'⟩

theorem Words.encode (w : Words M P A S) (p : Local M P) (ap : M.mem A P)
    (bp : M.mem (Label M n i j h) P) (sp : M.mem s P) (ep : M.mem E P)
    (nw : M.mem n M.omega) (sub : M.sub E (M.app S n))
    (step : Step M n A (M.app S n) i j h s E) :
    TruthRule M P (Parameters M S) (Label M n i j h) s (M.ordered n E) := by
  have z := p.trans _ p.nat _ (num_mem M 0)
  have v := p.trans _ p.nat _ (num_mem M 1)
  have a := p.ordered z v
  obtain ⟨np,c⟩ := components p.trans bp
  obtain ⟨ip,d⟩ := components p.trans c
  obtain ⟨jp,hp⟩ := components p.trans d
  have vp := edge_mem p.trans w.inside (w.read _ nw)
  exact ⟨S,w.inside,_,a,(ordered_in_iff p.trans (finite_parameters p.toFiniteCore w.inside) w.inside a).mpr rfl,
    _,z,_,v,(ordered_in_iff p.trans a z v).mpr rfl,_,np,_,vp,
    (graphIn_iff p.trans w.inside np vp).mpr (w.read _ nw),_,ep,
    (ordered_in_iff p.trans (p.ordered np ep) np ep).mpr rfl,(sub_iff p.trans ep).mpr sub,
    _,c,(ordered_in_iff p.trans bp np c).mpr rfl,_,ip,_,d,(ordered_in_iff p.trans c ip d).mpr rfl,
    _,jp,_,hp,(ordered_in_iff p.trans d jp hp).mpr rfl,
    (step_iff p.toFiniteCore ap vp ep sp nw (w.exact_at n nw)).mpr step⟩
end Calculus
end IU13B1.Neeman
