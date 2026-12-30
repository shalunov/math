import IU13BMountOrder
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

def NormalAt (M : ZFCModel.{0}) (X κ Λ F H : M.obj) :=
  ∀ S, M.mem S X → ∀ C, M.mem C X → graphIn M X F S C →
    (OrderAt M X κ S → OrderAt M X Λ C) ∧
    (∃ U, M.mem U X ∧ ∃ V, M.mem V X ∧ graphIn M X F U V ∧
      SwapAt M X κ S U ∧ SwapAt M X Λ C V) ∧
    ∀ U, M.mem U X → ∀ V, M.mem V X → graphIn M X H U V →
      ProjectAt M X κ S U → ProjectAt M X Λ C V

theorem normal_iff (h : FiniteCore M X) (kx : M.mem κ X) (lx : M.mem Λ X)
    (fx : M.mem F X) (hx : M.mem H X) (kt : M.isTrans κ) (lt : M.isTrans Λ) :
    NormalAt M X κ Λ F H ↔ OrderProjection M κ Λ F H := by
  have read {S C} (r : NormalAt M X κ Λ F H) (q : M.atPair F S C) :=
    r S (arg_left h.trans fx q) C (edge_mem h.trans fx q)
      ((graphIn_iff h.trans fx (arg_left h.trans fx q) (edge_mem h.trans fx q)).mpr q)
  constructor
  · intro r
    refine ⟨kt,lt,?_,?_,?_⟩
    · intro S C a p
      exact (order_iff h.trans lx (edge_mem h.trans fx a)).mp
        ((read r a).1 ((order_iff h.trans kx (arg_left h.trans fx a)).mpr p))
    · intro S C a
      obtain ⟨U,u,V,v,g,i,j⟩ := (read r a).2.1
      exact ⟨U,V,(graphIn_iff h.trans fx u v).mp g,
        (swap_iff h.trans kx (arg_left h.trans fx a) u).mp i,
        (swap_iff h.trans lx (edge_mem h.trans fx a) v).mp j⟩
    intro S C U V a b t
    have u := arg_left h.trans hx b
    have v := edge_mem h.trans hx b
    exact (project_iff h lx (edge_mem h.trans fx a) v).mp ((read r a).2.2 U u V v
      ((graphIn_iff h.trans hx u v).mpr b) ((project_iff h kx (arg_left h.trans fx a) u).mpr t))
  intro r S s C c q
  have a := (graphIn_iff h.trans fx s c).mp q
  obtain ⟨U,V,b,i,j⟩ := r.exchange _ _ a
  have u := arg_left h.trans fx b
  have v := edge_mem h.trans fx b
  refine ⟨fun p => (order_iff h.trans lx c).mpr (r.order S C a ((order_iff h.trans kx s).mp p)),
    ⟨U,u,V,v,(graphIn_iff h.trans fx u v).mpr b,(swap_iff h.trans kx s u).mpr i,
      (swap_iff h.trans lx c v).mpr j⟩,?_⟩
  intro A ax B bx g p
  exact (project_iff h lx c bx).mpr
    (r.projection _ _ _ _ a ((graphIn_iff h.trans hx ax bx).mp g) ((project_iff h kx s ax).mp p))
end IU13B1.Neeman
