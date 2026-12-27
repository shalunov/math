import Bundle16410
import ModelCount16410
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {X : Type u} {C : M.Ctx X} {f g : X → M.obj}
  {A B D θ s z : M.obj}

theorem DP.bound (a : DF C f) (b : DF C g) : DP C (fun x => M.AtMost (f x) (g x)) :=
  DP.lift3 (fun x y _ => M.AtMost x y) (fun i j _ => D.atMost M i j) a b b

theorem DP.finite (a : DF C f) : DP C (fun x => FiniteSet M (f x)) := by
  unfold FiniteSet
  apply DP.some
  exact (DP.mem (DF.here _) (DF.const _ _)).both (DP.equi a.up (DF.here _))

theorem finite_empty (M : ZFCModel.{u}) : FiniteSet M M.empty :=
  finite_of_le (M.refl_bound _) M.laws.infinity.1.1

theorem singleton_iff_mem (M : ZFCModel.{u}) (x y : M.obj) :
    M.mem x (M.singleton y) ↔ x=y :=
  (M.laws.pair_spec _ _ _).trans ⟨fun z => z.elim id id,Or.inl⟩

theorem finite_single (M : ZFCModel.{u}) (x : M.obj) : FiniteSet M (M.singleton x) := by
  have e : M.singleton x=M.adjoin M.empty x := by
    apply M.laws.ext
    intro y
    rw [M.singleton_iff_mem,M.adjoin_iff]
    exact ⟨Or.inr,fun p => p.elim (fun n => (M.laws.empty_spec _ n).elim) id⟩
  rw [e]; exact finite_adjoin M.finite_empty (M.laws.empty_spec _)

theorem finite_mult (p : M.Product A B D) (a : FiniteSet M A) (b : FiniteSet M B) :
    FiniteSet M D := by
  obtain ⟨i,v,e⟩ := a
  obtain ⟨j,w,q⟩ := b
  obtain ⟨Z,t⟩ := M.cartesian i j
  have l := count_product (a := ⟨i,v⟩) (b := ⟨j,w⟩) t
  exact finite_of_le (trans (product_bound p t (small_of_equinum e) (small_of_equinum q))
    (small_of_equinum l)) (N.mk i v * N.mk j w).nat

theorem finite_low (h : FiniteSet M A) (t : M.InfiniteCard θ) : M.AtMost A θ := by
  obtain ⟨n,v,e⟩ := h
  exact trans (small_of_equinum e) (trans (sub_bound (M.omega_ord.1 _ v)) (sub_bound (inf_sub t)))

theorem product_low (p : M.Product A B D) (h : M.InfiniteCard θ)
    (a : M.AtMost A θ) (b : M.AtMost B θ) : M.AtMost D θ := by
  obtain ⟨Z,z⟩ := M.cartesian θ θ
  exact trans (product_bound p z a b) (square h z)

theorem remove_point {n : M.N} (p : M.Equinum A n.next.val) :
    ∃ x C, M.mem x A ∧ M.Equinum C n.val ∧ (∀ y, M.mem y A ↔ M.mem y C ∨ y=x) := by
  obtain ⟨f,m,j,o⟩ := p
  obtain ⟨x,u,b⟩ := o n.val n.lt_next
  obtain ⟨C,e⟩ := M.defineSet A (fun y => ¬y=x) (by ev16410)
  have l (y) (v : M.mem y C) : M.mem (M.ev f y) n.val := by
    obtain ⟨z,t⟩ := (e _).mp v
    rw [ev_map m z]
    exact ((M.mem_succ _ _).mp (m.2 _ z).1).elim id fun q => (t (j _ _ z u (q.trans b.symm))).elim
  obtain ⟨g,k,s⟩ := M.func C n.val (M.ev f) (by ev16410) l
  have val (y) (v : M.mem y C) : M.app g y=M.app f y :=
    (ev_map k v).symm.trans ((s _ v).trans (ev_map m ((e _).mp v).1))
  refine ⟨x,C,u,⟨g,k,?_,?_⟩,?_⟩
  · exact fun y z a d p => j _ _ ((e _).mp a).1 ((e _).mp d).1
      ((val _ a).symm.trans (p.trans (val _ d)))
  · intro y hy
    obtain ⟨z,v,w⟩ := o _ ((M.mem_succ _ _).mpr (.inl hy))
    have a : M.mem z C := (e _).mpr ⟨v,fun eq => by
      subst z; rw [←w,b] at hy; exact not_self M _ hy⟩
    exact ⟨z,a,(val _ a).trans w⟩
  · exact fun y => ⟨fun v => (Classical.em (y=x)).elim Or.inr fun w => .inl ((e _).mpr ⟨v,w⟩),
      fun v => v.elim (fun w => ((e _).mp w).1) (fun q => q.symm ▸ u)⟩

theorem empty_count (p : M.Equinum A M.empty) : A=M.empty := by
  obtain ⟨f,h,_⟩ := p
  exact M.laws.ext _ _ fun _ => ⟨fun a => (M.laws.empty_spec _ (h.2 _ a).1).elim,
    fun b => (M.laws.empty_spec _ b).elim⟩

theorem fixed_subsets (h : M.InfiniteCard θ) (a : M.AtMost A θ) (n : M.N) :
    ∀ F, (∀ D, M.mem D F ↔ M.sub D A ∧ M.Equinum D n.val) → M.AtMost F θ := by
  refine N.ind (P := fun i => ∀ F, (∀ D, M.mem D F ↔ M.sub D A ∧ M.Equinum D i.val) →
      M.AtMost F θ) (by apply DP.every; apply DP.imp; ev16410; apply DP.bound <;> ev16410)
    ?_ ?_ n
  · intro F e
    exact trans (sub_bound (fun _ m => (M.singleton_iff_mem _ _).mpr (empty_count ((e _).mp m).2)))
      (finite_low (M.finite_single M.empty) h)
  intro i ih F e
  obtain ⟨S,t⟩ := M.defineSet (M.power A) (fun D => M.Equinum D i.val) (by ev16410)
  have s := ih S fun D => (t D).trans (and_congr_left fun _ => M.laws.power_spec _ _)
  obtain ⟨Z,z⟩ := M.cartesian A S
  obtain ⟨r,w⟩ := M.defineRel F Z (fun D u => ∃ x C, u=M.ordered x C ∧
    ∀ y, M.mem y D ↔ M.mem y C ∨ y=x) (by ev16410)
  refine trans (disjoint_codes w ?_ ?_) (product_low z h a s)
  · intro D v
    obtain ⟨d,q⟩ := (e _).mp v
    obtain ⟨x,C,m,l,p⟩ := remove_point q
    have k := (t C).mpr ⟨(M.laws.power_spec _ _).mpr (fun _ u => d _ ((p _).mpr (.inl u))),l⟩
    exact ⟨_,(z _).mpr ⟨_,_,d _ m,k,rfl⟩,_,_,rfl,p⟩
  · rintro _ _ _ _ _ _ ⟨x,C,rfl,u⟩ ⟨y,D,b,v⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) b
    exact M.laws.ext _ _ fun z => (u z).trans (v z).symm

theorem finite_subsets (h : M.InfiniteCard θ) (a : M.AtMost A θ) :
    ∃ F, M.AtMost F θ ∧ ∀ D, M.mem D F ↔ M.sub D A ∧ FiniteSet M D := by
  obtain ⟨F,t⟩ := M.defineSet (M.power A) (FiniteSet M) (DP.finite (DF.input M))
  have e (D) := (t D).trans (and_congr_left fun _ => M.laws.power_spec _ _)
  refine ⟨F,?_,e⟩
  obtain ⟨r,v⟩ := M.defineRel M.omega F (fun n D => M.Equinum D n) (by ev16410)
  apply cover_bound (r := r) h (sub_bound (inf_sub h))
  · intro D u
    obtain ⟨n,m,b⟩ := ((e D).mp u).2
    exact ⟨_,m,(v.2 _ _ m u).mpr b⟩
  · intro n m B f
    apply fixed_subsets h a ⟨n,m⟩ B
    intro D
    apply (f D).trans
    constructor
    · exact fun p => ⟨((e D).mp p.1).1,(v.2 _ _ m p.1).mp p.2⟩
    · rintro ⟨p,q⟩
      have l := (e D).mpr ⟨p,n,m,q⟩
      exact ⟨l,(v.2 _ _ m l).mpr q⟩

end IU16410.ZFCModel
