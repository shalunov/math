import ModelOrder16410
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {A B F x : M.obj}

theorem plus_point {n : N M} (p : M.Equinum A n.val)
    (e : ¬M.mem x A) (s : ∀ z, M.mem z B ↔ M.mem z A ∨ z=x) :
    M.Equinum B n.next.val := by
  obtain ⟨f,h,i,o⟩ := p
  let g := M.adjoin f (M.ordered x n.val)
  have pair (y z) : M.atPair g y z ↔ M.atPair f y z ∨ (y=x ∧ z=n.val) := by
    rw [Sets.atPair,show g = _ from rfl,M.adjoin_iff]
    exact or_congr Iff.rfl ⟨ordered_inj (M := M),fun ⟨rfl,rfl⟩ => rfl⟩
  have old (y) (u : M.mem y A) : M.app g y = M.app f y := by
    apply M.laws.application _ _ _ ((pair _ _).mpr (.inl (h.2 _ u).2))
    intro z hz
    exact ((pair _ _).mp hz).elim (fun q => (map_at h q).symm)
      fun r => (e (r.1 ▸ u)).elim
  have fresh : M.app g x = n.val := by
    apply M.laws.application _ _ _ ((pair _ _).mpr (.inr ⟨rfl,rfl⟩))
    intro z hz
    exact ((pair _ _).mp hz).elim (fun q => (e (pair_domain h q).1).elim) And.right
  refine ⟨g,⟨?_,?_⟩,?_,?_⟩
  · intro t ht
    rcases (M.adjoin_iff _ _ _).mp ht with q|q
    · obtain ⟨y,u,rfl⟩ := h.1 _ q
      exact ⟨y,(s _).mpr (.inl u),by rw [old _ u]⟩
    · exact ⟨x,(s _).mpr (.inr rfl),by rw [fresh]; exact q⟩
  · intro y hy
    rcases (s _).mp hy with u|rfl
    · rw [old _ u]
      exact ⟨(M.mem_succ _ _).mpr (.inl (h.2 _ u).1),(pair _ _).mpr (.inl (h.2 _ u).2)⟩
    · rw [fresh]
      exact ⟨(M.mem_succ _ _).mpr (.inr rfl),(pair _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  · intro y z hy hz t
    rcases (s _).mp hy with u|rfl <;> rcases (s _).mp hz with v|rfl
    · rw [old _ u,old _ v] at t; exact i _ _ u v t
    · rw [old _ u,fresh] at t; exact (not_self _ _ (t ▸ (h.2 _ u).1 : M.mem n.val n.val)).elim
    · rw [old _ v,fresh] at t; exact (not_self _ _ (t.symm ▸ (h.2 _ v).1 : M.mem n.val n.val)).elim
    · rfl
  · intro y hy
    rcases (M.mem_succ _ _).mp hy with u|rfl
    · obtain ⟨z,hz,rfl⟩ := o _ u
      exact ⟨_,(s _).mpr (.inl hz),old _ hz⟩
    · exact ⟨_,(s _).mpr (.inr rfl),fresh⟩

theorem eq_trans {D : M.obj} (h : M.Equinum A B) (k : M.Equinum B D) : M.Equinum A D :=
  antisymm (trans (small_of_equinum h) (small_of_equinum k)) (trans (sym_bound k) (sym_bound h))

theorem eq_symm (h : M.Equinum A B) : M.Equinum B A := antisymm (sym_bound h) (small_of_equinum h)

theorem count_union {a b : N M} (h : M.Equinum A a.val) (u : M.Equinum B b.val)
    (ds : ∀ z, M.mem z A → ¬ M.mem z B) (part : ∀ z, M.mem z F ↔ M.mem z A ∨ M.mem z B) :
    M.Equinum F (a+b).val := by
  obtain ⟨f,hf,j,o⟩ := u
  let W (i : N M) (z : M.obj) := M.mem z A ∨ ∃ y, M.atPair f z y ∧ M.mem y i.val
  have count (i : N M) : i ≤ b → ∀ D, (∀ z, M.mem z D ↔ W i z) → M.Equinum D (a+i).val := by
    refine N.ind (P := fun i => i ≤ b → ∀ D, (∀ z, M.mem z D ↔ W i z) →
      M.Equinum D (a+i).val) (by unfold W; pa16410) ?_ ?_ i
    · intro _ D t
      have e := M.laws.ext D A fun z => (t z).trans
        ⟨fun w => w.elim id fun ⟨_,_,v⟩ => (M.laws.empty_spec _ v).elim,Or.inl⟩
      rw [e,add_zero]; exact h
    · intro n ih v D t
      have lt := N.next_le_iff.mp v
      obtain ⟨y,hy,p⟩ := o n.val lt
      obtain ⟨C,hC⟩ := M.defineSet D (W n) (by unfold W; pa16410)
      have e (z) : M.mem z C ↔ W n z := by
        refine (hC z).trans ⟨And.right,fun q => ⟨(t z).mpr ?_,q⟩⟩
        exact q.elim Or.inl fun ⟨k,u,w⟩ => .inr ⟨_,u,(M.mem_succ _ _).mpr (.inl w)⟩
      rw [N.addS]
      apply plus_point (x := y) (ih lt.le C e)
      · intro w
        rcases (e y).mp w with r|⟨k,r,s⟩
        · exact ds y r hy
        · exact not_self M _ (((map_at hf r).symm.trans p) ▸ s : M.mem n.val n.val)
      intro z
      rw [t,e]
      constructor
      · rintro (q|⟨l,r,s⟩)
        · exact .inl (.inl q)
        rcases (M.mem_succ _ _).mp s with w|rfl
        · exact .inl (.inr ⟨_,r,w⟩)
        · exact .inr (j _ _ (pair_domain hf r).1 hy ((map_at hf r).trans p.symm))
      · rintro ((q|⟨k,r,s⟩)|rfl)
        · exact .inl q
        · exact .inr ⟨_,r,(M.mem_succ _ _).mpr (.inl s)⟩
        · exact .inr ⟨_,(hf.2 _ hy).2,(M.mem_succ _ _).mpr (.inr p)⟩
  apply count b le_rfl F
  intro z
  apply (part z).trans
  exact or_congr Iff.rfl ⟨fun m => ⟨_,(hf.2 _ m).2,(hf.2 _ m).1⟩,
    fun ⟨_,p,_⟩ => (pair_domain hf p).1⟩

theorem count_slice {a : N M} (x : M.obj) (h : ∀ z, M.mem z A ↔
    ∃ i, M.mem i a.val ∧ z = M.ordered i x) : M.Equinum A a.val := by
  obtain ⟨r,e⟩ := M.defineRel A a.val (fun z i => z=M.ordered i x) (by pa16410)
  obtain ⟨g,t⟩ := e.map fun z hz => by
    obtain ⟨i,m,q⟩ := (h z).mp hz
    exact ⟨i,m,q,fun _ _ p => (ordered_inj (M := M) (p.symm.trans q)).1⟩
  refine ⟨r,g,fun y z u v p => ?_,fun i m => ?_⟩
  · exact (t _ u).trans ((congrArg (fun j => M.ordered j x) p).trans (t _ v).symm)
  · have m' := (h _).mpr ⟨i,m,rfl⟩
    exact ⟨_,m',(ordered_inj (M := M) (t _ m')).1.symm⟩

theorem count_product {a b : N M} (s : M.Product a.val b.val A) :
    M.Equinum A (a*b).val := by
  refine N.ind (P := fun i => ∀ D, M.Product a.val i.val D → M.Equinum D (a*i).val)
    (by pa16410) ?_ ?_ b A s
  · intro D h
    have e : D = M.empty := M.laws.ext _ _ fun x =>
      ⟨fun u => by obtain ⟨_,_,_,p,_⟩ := (h _).mp u; exact (M.laws.empty_spec _ p).elim,
       fun p => (M.laws.empty_spec _ p).elim⟩
    rw [N.mul0,e]
    exact antisymm (M.refl_bound _) (M.refl_bound _)
  · intro i ih D h
    obtain ⟨U,u⟩ := M.cartesian a.val i.val
    obtain ⟨V,v⟩ := M.defineSet D (fun z => ∃ x, M.mem x a.val ∧ z=M.ordered x i.val)
      (by pa16410)
    have t (z) : M.mem z V ↔ ∃ x, M.mem x a.val ∧ z=M.ordered x i.val :=
      (v _).trans ⟨And.right,fun ⟨x,m,p⟩ => ⟨(h _).mpr ⟨x,_,m,i.lt_next,p⟩,x,m,p⟩⟩
    rw [N.mulS]
    apply count_union (ih _ u) (count_slice i.val t)
    · intro z p q
      obtain ⟨x,y,_,w,rfl⟩ := (u _).mp p
      obtain ⟨l,_,e⟩ := (t _).mp q
      exact not_self M _ ((ordered_inj (M := M) e).2 ▸ w : M.mem i.val i.val)
    intro z
    rw [h,u,t]
    constructor
    · rintro ⟨x,y,p,q,e⟩
      rcases (M.mem_succ _ _).mp q with r|rfl
      · exact .inl ⟨x,y,p,r,e⟩
      · exact .inr ⟨x,p,e⟩
    · rintro (⟨x,y,p,q,e⟩|⟨x,p,e⟩)
      · exact ⟨x,y,p,(M.mem_succ _ _).mpr (.inl q),e⟩
      · exact ⟨x,_,p,i.lt_next,e⟩

end IU16410.ZFCModel
