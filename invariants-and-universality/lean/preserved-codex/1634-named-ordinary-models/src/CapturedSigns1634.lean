import HorizontalCapture1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i x y z q d e r p f g u J F X A D O H K Y I L U V σ : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

include B v in
theorem vertex_bound (k : AtMost M a Y) (u : Y ⊆ C.graph.carrier) :
    ∃ z ∈ b, ∀ q d e r, GData q d e r ∈ Y → d ⊆ z := by
  obtain ⟨x,y,_⟩ := v.steps B
  obtain ⟨D,m,l,t⟩ := field_bag B (C := C) k u y.base (v.bc B).1 .vertices (by
    intro q d e r h
    have n : AtMost M omega d := ⟨h.dom,x.reduce B h.dom h.graph.2.1⟩
    exact ⟨h.graph.1,n.up B x⟩)
  obtain ⟨z,k,f⟩ := y.bound_set B (y.next.2.1.1.1 _ y.next.1 _ x.next.1) m l
  exact ⟨z,k,fun q d e r a _ v => f (t q d e r a v)⟩

include B in
theorem before_sub (h : Before M i u) (m : u ∈ M) (t : u ⊆ prod c (atoms b)) (l : u ⊆ r) :
    u ⊆ Trunc M i r := by
  intro z a
  obtain ⟨_,_,_,_,rfl⟩ := mem_prod.mp (t a)
  obtain ⟨j,b⟩ := B.unpair (B.transitive m a)
  exact (trunc_mem j b).mpr ⟨l a,h _ j _ b a⟩

include B v s in
theorem prior_witness (j : Listed M J i U V) (k : SignedBank C.graph (prod b b) b σ U V)
    (ic : i ∈ c) (a : BoundedBook M i U) (b' : BoundedBook M i V)
    (h : GView C q d e r) (l : pair (GData q d e r) (GData p f g u) ∈ C.graph.orderCode)
    (w : pair (pair x y) (GData p f g u) ∈ U ∨ pair (pair x y) (GData p f g u) ∈ V)
    (m : f ⊆ z) : Offered P J i x y z (Front M i q d e r) := by
  have t := (pair_mem_prod.mp (C.graph.order_sub l)).2
  obtain ⟨_,_,_,_,eq,n⟩ := graph_view C t
  obtain ⟨rfl,rfl,rfl,rfl⟩ := data_inj eq
  have y' : Before M i u := w.elim (a _ _ _ _ _) (b' _ _ _ _ _)
  have tiny : Tiny M (GData p f g u) z :=
    ⟨_,n.base_mem,_,n.dom,_,n.edges,_,n.entries.1,n.pieces B,m,n.targets B v s⟩
  obtain ⟨b,g,r'⟩ := graph_le C l
  have low := raw_full B P.locked h.dom h.edges
    (trunc_in B (B.transitive v.third.1 ic) h.entries.1) n.dom n.edges n.entries.1 b g
    (before_sub B y' n.entries.1 n.entries.2.1 r')
  have cm := C.graph.down C.graph.carrier_mem t
  exact w.imp (fun a => ⟨_,k.yes.1,_,k.no.1,j,_,cm,a,tiny,low⟩)
    (fun a => ⟨_,k.yes.1,_,k.no.1,j,_,cm,a,tiny,low⟩)

theorem HitsAt.lower {Q : InternalForcing M} (h : HitsAt Q U V i p)
    (l : pair q p ∈ Q.orderCode) : HitsAt Q U V i q := by
  obtain ⟨_,u,a,b⟩ := h
  exact ⟨_,u,order_mid Q l a,b⟩

end IU1634.Internal
