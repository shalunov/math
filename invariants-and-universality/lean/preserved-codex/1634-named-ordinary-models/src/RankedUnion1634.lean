import ConflictLimit1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {X Y A K : ZFSet.{u}}

theorem ord_inclusion (a : OrdinalSet X) (b : OrdinalSet Y) : X ⊆ Y ∨ Y ⊆ X := by
  by_cases p : ∃ x ∈ X, x ∉ Y
  · obtain ⟨x,u,m,h⟩ := (a.least p).exists
    right
    by_contra z
    have q : ∃ y ∈ Y, y ∉ X := by
      by_contra k
      exact z (fun y e => Classical.byContradiction fun f => k ⟨y,e,f⟩)
    obtain ⟨y,v,n,g⟩ := (b.least q).exists
    have e : x = y := by
      apply ZFSet.ext
      intro i
      constructor
      · intro t
        have f := Classical.byContradiction (h i t)
        exact (b.2.2 i f y v).resolve_right (fun p => n
          (p.elim (fun r => r ▸ a.1 _ u _ t) (fun r => a.1 _ (a.1 _ u _ t) _ r)))
      intro t
      have f := Classical.byContradiction (g i t)
      exact (a.2.2 i f x u).resolve_right (fun p => m
        (p.elim (fun r => r ▸ b.1 _ v _ t) (fun r => b.1 _ (b.1 _ v _ t) _ r)))
    exact n (e ▸ u)
  exact .inl (fun x e => Classical.byContradiction (fun f => p ⟨x,e,f⟩))

include B
theorem Ground.sum_bound (hx : X ∈ M) (hy : Y ∈ M) (hk : K ∈ M)
    (a : Below M X K) (b : Below M Y K) : Below M (X ∪ Y) (prod digits K) := by
  obtain ⟨F,fm,f⟩ := a
  obtain ⟨G,gm,g⟩ := b
  have z := B.transitive B.bits zero_digit
  have o := B.transitive B.bits one_digit
  let d := fun x i => ∃ j ∈ M, (x ∈ X ∧ pair x j ∈ F ∧ i = pair ∅ j) ∨
    (¬ x ∈ X ∧ pair x j ∈ G ∧ i = pair one j)
  have m : relation (X ∪ Y) (prod digits K) d ∈ M :=
    B.rel (B.space.union hx hy) (B.space.prod B.bits hk) (by unfold d; internal_def)
  refine ⟨_,m,⟨fun _ h => (mem_sep.mp h).1,?_⟩,?_⟩
  · intro x u
    by_cases p : x ∈ X
    · obtain ⟨j,t,_⟩ := f.1.2 _ p
      have r := (pair_mem_prod.mp (f.1.1 t)).2
      refine ⟨_,rel_mem.mpr ⟨u,pair_mem_prod.mpr ⟨zero_digit,r⟩,_,B.transitive hk r,
        .inl ⟨p,t,rfl⟩⟩,?_⟩
      intro i q
      obtain ⟨_,_,_,_,w⟩ := rel_mem.mp q
      obtain ⟨_,a,rfl⟩ := w.resolve_right (fun h => h.1 p)
      rw [func_single f.1 a t]
    obtain ⟨j,t,_⟩ := g.1.2 _ ((mem_union.mp u).resolve_left p)
    have r := (pair_mem_prod.mp (g.1.1 t)).2
    refine ⟨_,rel_mem.mpr ⟨u,pair_mem_prod.mpr ⟨one_digit,r⟩,_,B.transitive hk r,
      .inr ⟨p,t,rfl⟩⟩,?_⟩
    intro i q
    obtain ⟨_,_,_,_,w⟩ := rel_mem.mp q
    obtain ⟨_,a,rfl⟩ := w.resolve_left (fun h => p h.1)
    rw [func_single g.1 a t]
  intro x y t p q
  obtain ⟨_,_,_,_,r⟩ := rel_mem.mp p
  obtain ⟨_,_,_,_,s⟩ := rel_mem.mp q
  rcases r with ⟨_,r,rfl⟩|⟨_,r,rfl⟩ <;> rcases s with ⟨_,s,e⟩|⟨_,s,e⟩
  · exact f.2 _ _ _ ((pair_inj.mp e).2 ▸ r) s
  · exact (zero_ne_one (pair_inj.mp e).1).elim
  · exact (zero_ne_one (pair_inj.mp e).1.symm).elim
  exact g.2 _ _ _ ((pair_inj.mp e).2 ▸ r) s

theorem Ranked.of_le (h : Ranked M Y) (hx : X ∈ M) (k : Below M X Y) : Ranked M X := by
  obtain ⟨_,t,m,o,i⟩ := h
  exact ⟨hx,t,m,o,B.compose hx m k i⟩

theorem Ranked.sum (a : Ranked M X) (b : Ranked M Y) : Ranked M (X ∪ Y) := by
  obtain ⟨hx,i,im,u,p⟩ := a
  obtain ⟨hy,j,jm,v,q⟩ := b
  have common : ∃ t ∈ M, Infinite M t ∧ Below M X t ∧ Below M Y t := by
    rcases ord_inclusion u.1.1 v.1.1 with k|k
    · exact ⟨j,jm,v,B.compose hx jm p (B.below_sub im jm k),q⟩
    exact ⟨i,im,u,p,B.compose hy im q (B.below_sub jm im k)⟩
  obtain ⟨t,m,w,r,s⟩ := common
  have good : ∃ K ∈ M, Infinite M K ∧ t ⊆ K ∧ omega ⊆ K := by
    rcases ord_inclusion w.1.1 B.natInfinite.1.1 with k|k
    · exact ⟨omega,B.nat,B.natInfinite,k,fun _ e => e⟩
    exact ⟨t,m,w,fun _ e => e,k⟩
  obtain ⟨K,km,kw,kt,kn⟩ := good
  have d : digits.{u} ⊆ K := by
    intro x e
    apply kn
    rcases mem_pair.mp e with rfl|rfl
    · exact omega_zero
    exact number_mem 1
  have rank := Ranked.product B (T := K) ⟨km,K,km,kw,B.idBound km⟩ B.bits m d kt
  exact Ranked.of_le B rank (B.space.union hx hy) (B.sum_bound hx hy m r s)

theorem Ranked.mul (a : Ranked M X) (b : Ranked M Y) : Ranked M (prod X Y) :=
  Ranked.product B (Ranked.sum B a b) a.1 b.1 (fun _ h => mem_union.mpr (.inl h))
    (fun _ h => mem_union.mpr (.inr h))

end IU1634.Internal
