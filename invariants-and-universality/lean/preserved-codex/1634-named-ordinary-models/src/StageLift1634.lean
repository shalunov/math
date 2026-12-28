import StageCut1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i j q d e r p f g u J F X A D O H : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t)

include B v in
theorem Support.merge (h : Support M c b a r) (y : Support M c b a u) :
    Support M c b a (r ∪ u) := by
  have x := (v.steps B).1
  exact ⟨B.space.union h.1 y.1,fun _ m => (mem_union.mp m).elim
    (fun k => h.2.1 k) (fun k => y.2.1 k),_,x.next.1,
    x.base.sum B h.1 y.1 (x.reduce B h.1 h.2.2) (x.reduce B y.1 y.2.2)⟩

include B in
theorem GView.durable (s : LowerSigns P.locked c b O H) (h : GView C p f g u)
    (l : pair q p ∈ P.locked.orderCode) (dm : d ∈ M) (em : e ∈ M)
    (k : Graph M b a d e) (m : Induces d e f g)
    (y : Support M c b a r) (w : u ⊆ r) (im : i ∈ M)
    (am : A ∈ M) (x : pair i A ∈ u) :
    pair (pair i A) (Front M i q d e r) ∈ O ∧
      ∀ D ∈ M, pair i D ∈ u → pair (pair (pair i A) D) (Front M i q d e r) ∈ H := by
  have a := (passes_iff B h.base_mem h.dom h.edges h.entries).mp h.law _ im _ am x
  have z (D) := s (i := i) (x := A) (y := D) dm em (trunc_in B im y.1) k.1 k.edges_sub
    (fun _ t => y.2.1 ((trunc_cut M i r).1 t)) l m (trunc_mono M i w)
  exact ⟨(z A).1 a.1,fun _ n t => (z _).2 (a.2 _ n t)⟩

include B v in
theorem GView.reattach (s : LowerSigns P.locked c b O H)
    (h : GView C p f g u) (k : GView C q d e r) (b : Before M i r)
    (l : pair q p ∈ P.locked.orderCode) (m : Induces d e f g) (w : Trunc M i u ⊆ r) :
    GView C q d e (r ∪ u) := by
  have y := k.entries.merge B v h.entries
  have r' : r ⊆ r ∪ u := fun _ t => mem_union.mpr (.inl t)
  have u' : u ⊆ r ∪ u := fun _ t => mem_union.mpr (.inr t)
  refine ⟨k.base,k.dom,k.edges,k.graph,y,(passes_iff B k.base_mem k.dom k.edges y).mpr ?_⟩
  intro j jm A am x
  by_cases t : j ∈ i
  · have old {D} (n : D ∈ M) (u : pair j D ∈ r ∪ u) : pair j D ∈ r :=
      (mem_union.mp u).elim id (fun a => w ((trunc_mem jm n).mpr ⟨a,t⟩))
    have o := k.durable B s (P.locked.refl ⟨_,k.base⟩) k.dom k.edges k.graph
      (.self _ _) y r' jm am (old am x)
    exact ⟨o.1,fun _ n u => o.2 _ n (old n u)⟩
  have later {D} (n : D ∈ M) (a : pair j D ∈ r ∪ u) : pair j D ∈ u :=
    (mem_union.mp a).resolve_left (fun g => t (b j jm D n g))
  have o := h.durable B s l k.dom k.edges k.graph m y u' jm am (later am x)
  exact ⟨o.1,fun _ n u => o.2 _ n (later n u)⟩

end IU1634.Internal
