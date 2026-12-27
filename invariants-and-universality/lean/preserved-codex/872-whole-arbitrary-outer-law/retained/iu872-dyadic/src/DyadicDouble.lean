import DyadicPrice

/-!
A two-set cover at price k+1. Tag by the first applicable side of the
cover, and append the extra input bit to the price word. The resulting
injection still has the two-element factor on both sides.
-/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)

/-- Choose the first injection throughout the overlap. Its tag is zero. -/
private theorem dprice_tag {P F A B H a b : V}
    (cover : ∀ x, M.E x F → M.E x A ∨ M.E x B)
    (ia : M.Injects a (h.prod P A) H) (ib : M.Injects b (h.prod P B) H) :
    ∃ g, M.Injects g (h.prod P F) (h.prod H M.two) := by
  let R := fun i j => ∃ p x v, i = M.op p x ∧
    ((M.E x A ∧ M.App a i v ∧ j = M.op v M.zero) ∨
     (¬ M.E x A ∧ M.App b i v ∧ j = M.op v (M.succ M.zero)))
  have tot (i) (hi : M.E i (h.prod P F)) :
      ∃ j, M.E j (h.prod H M.two) ∧ R i j ∧
        ∀ k, M.E k (h.prod H M.two) → R i k → k = j := by
    obtain ⟨p,x,hp,hx,rfl⟩ := h.prod_iff.mp hi
    by_cases ha : M.E x A
    · obtain ⟨v,hv,av,u⟩ := ia.1.2 _ (h.op_mem.mpr ⟨hp,ha⟩)
      have z : M.E M.zero M.two := h.succ.mpr (.inl h.ord_next)
      refine ⟨_,h.op_mem.mpr ⟨hv,z⟩,⟨p,x,v,rfl,.inl ⟨ha,av,rfl⟩⟩,?_⟩
      rintro _ _ ⟨p',x',v',e,w⟩
      have ex := (h.op_inj.mp e).2
      subst x'
      rcases w with ⟨_,av',rfl⟩|⟨na,_,_⟩
      · rw [u _ av']
      · exact (na ha).elim
    · have hb := (cover _ hx).resolve_left ha
      obtain ⟨v,hv,bv,u⟩ := ib.1.2 _ (h.op_mem.mpr ⟨hp,hb⟩)
      have o : M.E (M.succ M.zero) M.two := h.ord_next
      refine ⟨_,h.op_mem.mpr ⟨hv,o⟩,⟨p,x,v,rfl,.inr ⟨ha,bv,rfl⟩⟩,?_⟩
      rintro _ _ ⟨p',x',v',e,w⟩
      have ex := (h.op_inj.mp e).2
      subst x'
      rcases w with ⟨a',_,_⟩|⟨_,bv',rfl⟩
      · exact (ha a').elim
      · rw [u _ bv']
  obtain ⟨g,fg,eg⟩ := h.function _ _ R (by unfold R; zf_form) tot
  refine ⟨g,fg,?_⟩
  intro i j k ik jk
  obtain ⟨_,_,_,_,v,_,u⟩ := (eg _ _).mp ik
  obtain ⟨_,_,_,_,w,_,d⟩ := (eg _ _).mp jk
  rcases u with ⟨_,av,rfl⟩|⟨_,bv,rfl⟩
  · rcases d with ⟨_,aw,e⟩|⟨_,_,e⟩
    · exact ia.2 _ _ _ av ((h.op_inj.mp e).1.symm ▸ aw : M.App a j v)
    · exact (h.succ_ne_zero (h.op_inj.mp e).2.symm).elim
  · rcases d with ⟨_,_,e⟩|⟨_,bw,e⟩
    · exact (h.succ_ne_zero (h.op_inj.mp e).2).elim
    · exact ib.2 _ _ _ bv ((h.op_inj.mp e).1.symm ▸ bw : M.App b j v)

theorem dprice_double {F A B k H : V}
    (cover : ∀ x, M.E x F → M.E x A ∨ M.E x B)
    (a : M.DPrice (M.succ k) A H) (b : M.DPrice (M.succ k) B H) :
    ∃ t, M.Injects t (h.prod (h.prod (h.space k M.two) F) M.two) (h.prod H M.two) := by
  obtain ⟨_,ia⟩ := h.dprice_iff.mp a
  obtain ⟨_,ib⟩ := h.dprice_iff.mp b
  obtain ⟨g,ig⟩ := h.dprice_tag cover ia ib
  let D := h.prod (h.prod (h.space k M.two) F) M.two
  let R := fun i j => ∃ p x t u, i = M.op (M.op p x) t ∧
    M.E u (h.space (M.succ k) M.two) ∧ M.Sub p u ∧ M.App u k t ∧ M.App g (M.op u x) j
  have tot (i) (hi : M.E i D) :
      ∃ j, M.E j (h.prod H M.two) ∧ R i j ∧
        ∀ y, M.E y (h.prod H M.two) → R i y → y = j := by
    obtain ⟨px,t,hpx,ht,rfl⟩ := h.prod_iff.mp hi
    obtain ⟨p,x,hp,hx,rfl⟩ := h.prod_iff.mp hpx
    have fp := h.space_iff.mp hp
    obtain ⟨u,fu,su,au⟩ := h.dprice_append fp ht
    have hu := h.space_iff.mpr fu
    obtain ⟨j,hj,gj,un⟩ := ig.1.2 _ (h.op_mem.mpr ⟨hu,hx⟩)
    refine ⟨j,hj,⟨p,x,t,u,rfl,hu,su,au,gj⟩,?_⟩
    rintro y _ ⟨p',x',t',v,e,hv,sv,av,gy⟩
    obtain ⟨ex,et⟩ := h.op_inj.mp e
    obtain ⟨ep,ex'⟩ := h.op_inj.mp ex
    subst p' x' t'
    have eu := h.dprice_append_eq fu (h.space_iff.mp hv) fp su sv au av
    subst v
    exact un _ gy
  obtain ⟨d,fd,ed⟩ := h.function _ _ R (by unfold R Sub; zf_form) tot
  refine ⟨d,fd,?_⟩
  intro i j y iy jy
  obtain ⟨hi,_,p,x,t,u,rfl,hu,su,au,gy⟩ := (ed _ _).mp iy
  obtain ⟨hj,_,q,x',t',u',rfl,_,su',au',gy'⟩ := (ed _ _).mp jy
  obtain ⟨eu,ex⟩ := h.op_inj.mp (ig.2 _ _ _ gy gy')
  subst u' x'
  have fp := h.space_iff.mp (h.op_mem.mp (h.op_mem.mp hi).1).1
  have fq := h.space_iff.mp (h.op_mem.mp (h.op_mem.mp hj).1).1
  have fu := h.space_iff.mp hu
  exact h.op_inj.mpr ⟨h.op_inj.mpr ⟨h.dprice_sub_eq fp fq fu su su',rfl⟩,
    h.app_unique fu au au'⟩

end IU872.ZF.Ops.Model
