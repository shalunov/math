import CoupleRule1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c i x y z w q d e r p f g s J X A D O H : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H}

include B in
theorem PairRule.lower (h : PairRule P J i A D p f g s) (l : pair q p ∈ P.locked.orderCode)
    (a : Induces d e f g) (m : s ⊆ r) (dm : d ∈ M) (em : e ∈ M) (rm : r ∈ M) :
    PairRule P J i A D q d e r := by
  intro x z u
  obtain ⟨k,t⟩ := h x z u
  refine ⟨k,?_⟩
  intro y w n o
  obtain ⟨i,j,s⟩ := t y w n o
  have b := a.2 _ i _ j
  exact ⟨a.1 i,a.1 j,fun p => (s.1 (b.mp p)).monotone l a m dm em rm B,
    fun p => (s.2 (fun t => p (b.mpr t))).monotone l a m dm em rm B⟩

include B in
theorem edge_book_lower (bm : b ∈ M) (cm : c ∈ M) (k : RawSpace P X)
    (dm : d ∈ M) (em : e ∈ M) (rm : r ∈ M) (db : d ⊆ b) (eb : e ⊆ prod b b)
    (rc : r ⊆ prod c (atoms b)) (l : pair q p ∈ P.locked.orderCode)
    (h : Induces d e f g) (m : s ⊆ r)
    (u : pair (pair (pair i A) D) (GData p f g s) ∈ edgeBook P J X) :
    pair (pair (pair i A) D) (GData q d e r) ∈ edgeBook P J X := by
  obtain ⟨ic,a,b,_,w⟩ := (edge_book_iff B bm cm k).mp u
  have y := (pair_mem_prod.mp (P.locked.order_sub l)).1
  exact (edge_book_iff B bm cm k).mpr
    ⟨ic,a,b,k.data y dm em rm db eb rc,w.lower B l h m dm em rm⟩

include B in
theorem GView.pair_rule (bm : b ∈ M) (cm : c ∈ M) (k : RawSpace P X)
    (u : H = edgeBook P J X) (h : GView C q d e r)
    (m : pair i A ∈ r) (n : pair i D ∈ r) :
    PairRule P J i A D q d e (Trunc M i r) := by
  have a := (passes_iff B h.base_mem h.dom h.edges h.entries).mp h.law
  obtain ⟨im,am⟩ := B.unpair (B.transitive h.entries.1 m)
  have dm := (B.unpair (B.transitive h.entries.1 n)).2
  have f := (a _ im _ am m).2 _ dm n
  rw [u] at f
  exact ((edge_book_iff B bm cm k).mp f).2.2.2.2

theorem image_inj (h : imageAtom x z = imageAtom y w) : x = y ∧ z = w :=
  pair_inj.mp (pair_inj.mp h).2

theorem image_ne_ban : imageAtom x z ≠ banAtom w :=
  fun h => zero_ne_one (pair_inj.mp h).1

end IU1634.Internal
