import GraphComparison1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c O H q d e r i x y z : ZFSet.{u}} {P : Plain M a b c}
    {C : Comparison P O H} {G : Set C.graph.Conditions}

def imageAtom (x z : ZFSet.{u}) := pair ∅ (pair x z)
def banAtom (z : ZFSet.{u}) := pair one z
def Paint (r i x z : ZFSet.{u}) := pair i (imageAtom x z) ∈ r
def BlockedAt (r i z : ZFSet.{u}) := pair i (banAtom z) ∈ r

def Shows (M p i x z : ZFSet.{u}) := GHas M .signs p (pair i (imageAtom x z))

theorem Paint.typed (s : Support M c b a r) (m : Paint r i x z) :
    i ∈ c ∧ x ∈ b ∧ z ∈ b := by
  obtain ⟨k,f⟩ := pair_mem_prod.mp (s.2.1 m)
  rcases mem_union.mp f with f|f
  · exact ⟨k,pair_mem_prod.mp (pair_mem_prod.mp f).2⟩
  exact (zero_ne_one (mem_singleton.mp (pair_mem_prod.mp f).1)).elim

include B in
theorem GView.shows_iff (h : GView C q d e r) :
    Shows M (GData q d e r) i x z ↔ Paint r i x z := h.field B .signs

include B in
theorem shows_le {p w : C.graph.Conditions} (le : C.graph.le w p) (s : Shows M p.val i x z) :
    Shows M w.val i x z := by
  obtain ⟨_,_,_,_,u,h⟩ := graph_view C p.property
  obtain ⟨_,_,_,_,v,k⟩ := graph_view C w.property
  change pair w.val p.val ∈ C.graph.orderCode at le
  rw [u,v] at le
  rw [u,h.shows_iff B] at s
  rw [v,k.shows_iff B]
  exact (graph_le C le).2.2 s

include B in
theorem GView.host_edge (bm : b ∈ M) (g : Generic C.graph G)
    (h : GView C q d e r) (m : (⟨_,h.valid⟩ : C.graph.Conditions) ∈ G)
    (u : x ∈ d) (w : y ∈ d) :
    pair x y ∈ val C.graph G C.host ↔ x ≠ y ∧ pair x y ∈ e := by
  have k := h.graph.1 u
  have j := h.graph.1 w
  have xm := B.transitive bm k
  have ym := B.transitive bm j
  rw [C.middle.1.2.2 g]
  constructor
  · rintro ⟨_,p,hp,s⟩
    obtain ⟨p',D,E,S,ep,v⟩ := graph_view C p.property
    have a := (rel_mem.mp s).2.2
    rw [ep] at a
    obtain ⟨ne,a⟩ := (edge_iff B.space xm ym v.base_mem v.dom v.entries.1 v.edges).mp a
    obtain ⟨t,_,l,n⟩ := g.directed hp m
    obtain ⟨_,_,_,_,et,_⟩ := graph_view C t.property
    change pair t.val p.val ∈ C.graph.orderCode at l
    change pair t.val (GData q d e r) ∈ C.graph.orderCode at n
    rw [et,ep] at l
    rw [et] at n
    obtain ⟨x',y'⟩ := pair_mem_prod.mp (v.graph.2.2.1 a)
    exact ⟨ne,((graph_le C n).2.1.2 _ u _ w).mp (((graph_le C l).2.1.2 _ x' _ y').mpr a)⟩
  intro a
  have t := pair_mem_prod.mpr ⟨k,j⟩
  exact ⟨t,_,m,rel_mem.mpr ⟨t,h.valid,
    (edge_iff B.space xm ym h.base_mem h.dom h.entries.1 h.edges).mpr a⟩⟩

end IU1634.Internal
