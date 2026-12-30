import IU13BMountTruthGenerate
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

open HullCode.Book

theorem generates (p : Local M P) (ap : M.mem A P) (w : Words M P A S)
    (k : Written M (TruthRule M) P B W (Parameters M S) K)
    (st : Stable M K U) (nw : M.mem n M.omega) (e : V = M.app S n)
    (ev : ∀ R, Closed M n A A V V R → M.atPair R E E) : GeneratedAt M P V U n E := by
  have np := p.trans _ p.nat _ nw
  have vp : M.mem V P := e.symm ▸ edge_mem p.trans w.inside (w.read _ nw)
  have c : codes M n A V := e.symm ▸ w.exact_at _ nw
  obtain ⟨L,d⟩ := M.cut (M.power V) (push P (push U (M.env n)))
    (fun v => M.mem (v 0) (v 1) ∧ M.atPair (v 2) (v 3) (v 0)) (by sets16410)
  change ∀ D, M.mem D L ↔ M.mem D (M.power V) ∧ M.mem D P ∧ M.atPair U n D at d
  have l D : M.mem D L ↔ GeneratedAt M P V U n D := by
    rw [d,M.laws.power_spec]
    exact ⟨fun ⟨x,y,z⟩ => ⟨y,x,z⟩,fun ⟨x,y,z⟩ => ⟨y,x,z⟩⟩
  obtain ⟨R,r⟩ := M.cartesian L L
  have edge D F : M.atPair R D F ↔ GeneratedAt M P V U n D ∧ GeneratedAt M P V U n F := by
    constructor
    · intro g
      obtain ⟨_,_,a,b,t⟩ := (r _).mp g
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) t
      exact ⟨(l _).mp a,(l _).mp b⟩
    exact fun g => (r _).mpr ⟨_,_,(l _).mpr g.1,(l _).mpr g.2,rfl⟩
  refine ((edge _ _).mp (ev R ⟨?_,?_,?_,?_⟩)).1
  · intro i j a b D F t
    apply (edge _ _).mpr
    rcases t with ⟨d,f⟩|⟨d,f⟩ <;>
      exact ⟨make_atom p ap w k st nw e a b d,make_atom p ap w k st nw e a b f⟩
  · intro D F g G J a b
    obtain ⟨u,v⟩ := (edge _ _).mp g
    exact (edge _ _).mpr
      ⟨make_operation p ap w k st nw e u u (p.neg_mem vp u.1 a) (.inl ⟨rfl,rfl,a⟩),
       make_operation p ap w k st nw e v v (p.neg_mem vp v.1 b) (.inl ⟨rfl,rfl,b⟩)⟩
  · intro D F G J g h L N a b
    obtain ⟨u,v⟩ := (edge _ _).mp g
    obtain ⟨x,y⟩ := (edge _ _).mp h
    exact (edge _ _).mpr
      ⟨make_operation p ap w k st nw e u x (p.meet_mem u.1 u.2.1 x.1 a) (.inr (.inl ⟨rfl,rfl,a⟩)),
       make_operation p ap w k st nw e v y (p.meet_mem v.1 v.2.1 y.1 b) (.inr (.inl ⟨rfl,rfl,b⟩))⟩
  intro i hi D F g G J a b
  obtain ⟨u,v⟩ := (edge _ _).mp g
  exact (edge _ _).mpr
    ⟨make_operation p ap w k st nw e u u (p.projection_mem np ap vp c hi u.1 u.2.1 a)
        (.inr (.inr ⟨hi,rfl,a⟩)),
     make_operation p ap w k st nw e v v (p.projection_mem np ap vp c hi v.1 v.2.1 b)
        (.inr (.inr ⟨hi,rfl,b⟩))⟩
end Calculus
end IU13B1.Neeman
