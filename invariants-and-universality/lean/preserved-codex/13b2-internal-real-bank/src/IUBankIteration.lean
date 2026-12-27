import IUBankReadout

/-! Countable-support iteration with a ground table T of allowed names at
a prefix and a ground table D of forced comparisons. No projection axiom. -/

set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel.Bank13B2
open IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}


variable {p q a x y v w r s T D P L : M.obj}

def graphCS (M : ZFCModel.{u}) (p : M.obj) :=
  (∀ t, M.mem t p → ∃ x v, t = M.ordered x v) ∧
  (∀ x v w, M.atPair p x v → M.atPair p x w → v = w) ∧
  ∃ A, M.sub A M.omegaTwo ∧ M.AtMost A M.omega ∧ ∀ x, support M p x → M.mem x A

def allows (M : ZFCModel.{u}) (T p x v : M.obj) :=
  ∃ r t, Prefix M p x r ∧ t = M.ordered x v ∧ M.atPair T r t

def extendsAt (M : ZFCModel.{u}) (D p x v w : M.obj) :=
  v = w ∨ ∃ r, Prefix M p x r ∧ M.atPair D r (M.ordered x (M.ordered v w))

def below (M : ZFCModel.{u}) (D p q : M.obj) :=
  ∀ x w, M.atPair q x w → ∃ v, M.atPair p x v ∧ extendsAt M D p x v w

structure Iteration (M : ZFCModel.{u}) (P L T D : M.obj) : Prop where
  conditions : ∀ p, M.mem p P ↔ graphCS M p ∧ ∀ x v, M.atPair p x v → allows M T p x v
  order : ∀ p q, M.mem p P → M.mem q P → (M.atPair L p q ↔ below M D p q)
  transitive : ∀ p q r, M.mem p P → M.mem q P → M.mem r P →
    M.atPair L p q → M.atPair L q r → M.atPair L p r
  strengthen : ∀ x v r s, M.mem x M.omegaTwo → M.mem r P → M.mem s P →
    early M r x → early M s x → M.atPair L s r →
    M.atPair T r (M.ordered x v) → M.atPair T s (M.ordered x v)

theorem Iteration.orderOn (it : Iteration M P L T D) : OrderOn M P L :=
  ⟨fun _ h => (it.order _ _ h h).mpr (fun _ v e => ⟨v,e,.inl rfl⟩),it.transitive⟩

theorem Iteration.supports (it : Iteration M P L T D) : countableSupports M P := by
  intro p hp
  obtain ⟨A,hA,sm,cover⟩ := ((it.conditions p).mp hp).1.2.2
  obtain ⟨S,hS⟩ := M.cut A (M.env p)
    (fun z => support M (z 1) (z 0)) (by unfold support; int16410)
  have s : M.sub S A := fun x h => ((hS x).mp h).1
  exact ⟨S,trans (sub_bound s) sm,fun x h => hA _ (s x h),fun x =>
    ⟨fun h => (hS x).mpr ⟨cover x h,h⟩,fun h => ((hS x).mp h).2⟩⟩

theorem restrict_pair (pr : Prefix M p a q) (x v : M.obj) :
    M.atPair q x v ↔ M.atPair p x v ∧ M.mem x a :=
  ⟨fun h => ⟨((pr _).mp h).1,prefix_early pr x ⟨v,h⟩⟩,
    fun h => (pr _).mpr ⟨h.1,x,v,rfl,h.2⟩⟩

theorem shorten (pr : Prefix M p a q) (sub : M.sub x a) :
    Prefix M q x r ↔ Prefix M p x r := by
  have f (t) (h : ∃ z v, t = M.ordered z v ∧ M.mem z x) :
      M.mem t q ↔ M.mem t p := by
    obtain ⟨z,v,rfl,u⟩ := h
    exact ⟨fun b => ((pr _).mp b).1,fun b => (pr _).mpr ⟨b,z,v,rfl,sub z u⟩⟩
  exact ⟨fun h t => (h t).trans ⟨fun ⟨e,d⟩ => ⟨(f t d).mp e,d⟩,
      fun ⟨e,d⟩ => ⟨(f t d).mpr e,d⟩⟩,
    fun h t => (h t).trans ⟨fun ⟨e,d⟩ => ⟨(f t d).mpr e,d⟩,
      fun ⟨e,d⟩ => ⟨(f t d).mp e,d⟩⟩⟩

theorem graph_prefix (g : graphCS M p) (pr : Prefix M p a q) : graphCS M q := by
  obtain ⟨u,h,A,e,f,b⟩ := g
  exact ⟨fun t ht => u _ ((pr _).mp ht).1,
    fun x i j l k => h x i j ((pr _).mp l).1 ((pr _).mp k).1,
    A,e,f,fun x ⟨v,hv⟩ => b x ⟨v,((pr _).mp hv).1⟩⟩

theorem allowed_prefix (pr : Prefix M p a q) (o : M.Ordinal a)
    (g : graphCS M p) (h : ∀ x v, M.atPair p x v → M.mem x a → allows M T p x v)
    (it : Iteration M P L T D) : M.mem q P := by
  refine (it.conditions q).mpr ⟨graph_prefix g pr,?_⟩
  intro x v e
  obtain ⟨u,t⟩ := (restrict_pair pr _ _).mp e
  obtain ⟨z,b,w,j,k⟩ := h x v u t
  exact ⟨z,b,(shorten pr (o.1 _ t)).mpr w,j,k⟩

theorem prefix_condition (it : Iteration M P L T D) (hp : M.mem p P)
    (o : M.Ordinal a) (pr : Prefix M p a q) : M.mem q P := by
  obtain ⟨g,h⟩ := (it.conditions _).mp hp
  exact allowed_prefix pr o g (fun x v e _ => h x v e) it

theorem below_restrict (o : M.Ordinal a) (pr : Prefix M p a q)
    (h : below M D p r) (l : early M r a) : below M D q r := by
  intro x w e
  have t := l x ⟨w,e⟩
  obtain ⟨v,hv,u⟩ := h _ _ e
  refine ⟨v,(restrict_pair pr _ _).mpr ⟨hv,t⟩,?_⟩
  rcases u with z|⟨b,f,k⟩
  · exact .inl z
  · exact .inr ⟨b,(shorten pr (o.1 _ t)).mpr f,k⟩

theorem both_prefixes (o : M.Ordinal a) (pr : Prefix M p a r)
    (qs : Prefix M q a s) (h : below M D p q) : below M D r s :=
  below_restrict o pr (fun x w e => h x w ((qs _).mp e).1) (prefix_early qs)

theorem count_union {A B : M.obj} (u : M.AtMost A M.omega) (v : M.AtMost B M.omega) :
    ∃ S, M.AtMost S M.omega ∧ ∀ x, M.mem x S ↔ M.mem x A ∨ M.mem x B := by
  let S := M.sUnion (M.pair A B)
  have h (x) : M.mem x S ↔ M.mem x A ∨ M.mem x B := by
    unfold S
    rw [M.laws.union_spec]
    constructor
    · rintro ⟨t,p,q⟩
      rcases (M.laws.pair_spec _ _ _).mp p with e|e <;> subst t
      · exact .inl q
      · exact .inr q
    · rintro (p|p)
      · exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),p⟩
      · exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),p⟩
  obtain ⟨R,hR⟩ := M.relate M.omega S (push A (push B (M.env M.empty)))
    (fun z => (z 0 = z 4 ∧ M.mem (z 1) (z 2)) ∨ (¬z 0 = z 4 ∧ M.mem (z 1) (z 3)))
    (by int16410)
  change M.Rel M.omega S R (fun i x => (i = M.empty ∧ M.mem x A) ∨
    (¬i = M.empty ∧ M.mem x B)) at hR
  refine ⟨S,cover_bound (r := R) ⟨M.omega_card,.inl rfl⟩ (M.refl_bound M.omega) ?_ ?_,h⟩
  · intro x hx
    have z := M.laws.infinity.1.1
    rcases (h x).mp hx with e|e
    · exact ⟨_,z,(hR.2 _ _ z hx).mpr (.inl ⟨rfl,e⟩)⟩
    · have l := M.laws.infinity.1.2 _ z
      exact ⟨_,l,(hR.2 _ _ l hx).mpr (.inr ⟨M.succ_ne _,e⟩)⟩
  · intro i hi U hu
    have d (x) (e : M.mem x U) :=
      (hR.2 _ _ hi ((hu _).mp e).1).mp ((hu _).mp e).2
    by_cases t : i = M.empty
    · exact trans (sub_bound (fun x e => ((d x e).resolve_right (fun k => k.1 t)).2)) u
    · exact trans (sub_bound (fun x e => ((d x e).resolve_left (fun k => t k.1)).2)) v

end IU16410.ZFCModel.Bank13B2
