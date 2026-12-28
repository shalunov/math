import FiniteWidth1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {Q : InternalForcing M} {X : ZFSet.{u}} (B : Ground M l)
    (h : IsCohen M X omega Q)

include h in
theorem IsCohen.finite (p : Q.Conditions) : (p.val : Set ZFSet.{u}).Finite := by
  obtain ⟨_,d,_,_,k,v⟩ := (h.cond _).mp p.property
  have digit : (digits.{u} : Set ZFSet.{u}).Finite := by
    change (({∅,one} : ZFSet.{u}) : Set ZFSet.{u}).Finite
    rw [coe_insert,coe_singleton]
    exact (Set.finite_singleton _).insert _
  apply (((finite_domain k).prod digit).image (fun u => pair u.1 u.2)).subset
  intro z hz
  obtain ⟨x,a,y,b,rfl⟩ := mem_prod.mp (v.1 hz)
  exact ⟨(x,y),⟨a,b⟩,rfl⟩

include h in
theorem IsCohen.noTwin (p : Q.Conditions) : NoTwin (p.val : Set ZFSet.{u}) := by
  obtain ⟨_,_,v⟩ := h.typed p
  exact fun _ _ _ => func_single v

include B h in
theorem IsCohen.merge (p q : Q.Conditions)
    (k : ¬ Clash (p.val : Set ZFSet.{u}) (q.val : Set ZFSet.{u})) :
    ∃ u : Q.Conditions, Q.le u p ∧ Q.le u q := by
  obtain ⟨pm,d,dm,ds,a,f⟩ := (h.cond _).mp p.property
  obtain ⟨qm,e,em,es,b,g⟩ := (h.cond _).mp q.property
  have l {x y z} (r : pair x y ∈ p.val) (s : pair x z ∈ q.val) : y = z :=
    Classical.byContradiction fun ne => k ⟨x,y,z,(pair_mem_prod.mp (f.1 r)).2,
      (pair_mem_prod.mp (g.1 s)).2,r,s,ne⟩
  have fn : IsFunc (d ∪ e) digits (p.val ∪ q.val) := by
    refine ⟨?_,?_⟩
    · intro z w
      rcases mem_union.mp w with r|r
      · obtain ⟨x,u,y,v,rfl⟩ := mem_prod.mp (f.1 r)
        exact pair_mem_prod.mpr ⟨mem_union.mpr (.inl u),v⟩
      obtain ⟨x,u,y,v,rfl⟩ := mem_prod.mp (g.1 r)
      exact pair_mem_prod.mpr ⟨mem_union.mpr (.inr u),v⟩
    intro x u
    rcases mem_union.mp u with r|r
    · obtain ⟨y,v,_⟩ := f.2 _ r
      exact ⟨y,mem_union.mpr (.inl v),fun _ t =>
        (mem_union.mp t).elim (fun s => func_single f s v) (fun s => (l v s).symm)⟩
    obtain ⟨y,v,_⟩ := g.2 _ r
    exact ⟨y,mem_union.mpr (.inr v),fun _ t =>
      (mem_union.mp t).elim (fun s => l s v) (fun s => func_single g s v)⟩
  have hm := B.space.union dm em
  have u : p.val ∪ q.val ∈ Q.carrier := (h.cond _).mpr
    ⟨B.space.union pm qm,_,hm,fun _ t => (mem_union.mp t).elim (fun w => ds w) (fun w => es w),
      B.finite_small hm (by rw [coe_union]; exact (finite_domain a).union (finite_domain b)),fn⟩
  exact ⟨⟨_,u⟩,(h.order _ _).mpr (fun _ t => mem_union.mpr (.inl t)),
    (h.order _ _).mpr (fun _ t => mem_union.mpr (.inr t))⟩

include B h in
theorem cohen_width_bound {k : ZFSet.{u}} (hk : k ∈ omega)
    {ι : Type*} (S : Set ι) (q : ι → Q.Conditions) (hs : S.Finite)
    (width : ∀ i ∈ S, Width M (q i).val k)
    (apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ u : Q.Conditions,
      Q.le u (q i) → Q.le u (q j) → False) :
    S.ncard ≤ clashBound (k : Set ZFSet.{u}).ncard := by
  apply clash_bound _ S (fun i => (q i).val) hs
  · exact fun i w => ⟨h.finite _,B.width_bound (Q.down Q.carrier_mem (q i).property) hk
      (width i w),h.noTwin _⟩
  intro i u j v ne
  by_contra k
  obtain ⟨x,a,b⟩ := IsCohen.merge B h (q i) (q j) k
  exact apart i u j v ne x a b

end IU1634.Internal
