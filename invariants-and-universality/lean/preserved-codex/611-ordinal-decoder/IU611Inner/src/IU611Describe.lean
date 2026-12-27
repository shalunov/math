import IU611Context

/-! Elementary predicates in contexts. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u}
variable {E : Context M α} {P Q : α → Prop} {a b c w : α → M.obj}

theorem D.eq (h : E.V a) (k : E.V b) : D E (fun x => a x = b x) :=
  two (R := Eq) ⟨.eq 1 0,env M.empty,fun _ _ => Iff.rfl⟩ h k

theorem D.mem (h : E.V a) (k : E.V b) : D E (fun x => M.mem (a x) (b x)) :=
  two (R := M.mem) ⟨.mem 1 0,env M.empty,fun _ _ => Iff.rfl⟩ h k

theorem D.sub (h : E.V a) (k : E.V b) : D E (fun x => M.sub (a x) (b x)) :=
  two (R := M.sub) ⟨F.sub 1 0,env M.empty,fun _ _ => F.subH⟩ h k

theorem D.trans (h : E.V a) : D E (fun x => M.isTrans (a x)) :=
  one (R := M.isTrans) ⟨F.trans 0,env M.empty,fun _ => F.transH⟩ h

theorem D.ord (h : E.V a) : D E (fun x => M.Ordinal (a x)) :=
  one (R := M.Ordinal) ⟨F.ord 0,env M.empty,fun _ => F.ordH⟩ h

variable [z : ZF M]

theorem D.pair (h : E.V a) (k : E.V b) (l : E.V c) :
    D E (fun x => a x = M.pair (b x) (c x)) := by
  refine ⟨F.pair 0 1 2,fun x => push (a x) (push (b x) (env (c x))),?_,fun _ => F.pairH⟩
  rintro (_|_|i)
  · exact h
  · exact k
  exact l

theorem D.op (h : E.V a) (k : E.V b) (l : E.V c) :
    D E (fun x => a x = M.ordered (b x) (c x)) := by
  refine ⟨F.op 0 1 2,fun x => push (a x) (push (b x) (env (c x))),?_,fun _ => F.opH⟩
  rintro (_|_|i)
  · exact h
  · exact k
  exact l

theorem D.edge (h : E.V a) (k : E.V b) (l : E.V c) :
    D E (fun x => M.atPair (a x) (b x) (c x)) := by
  refine ⟨F.edge 0 1 2,fun x => push (a x) (push (b x) (env (c x))),?_,fun _ => F.edgeH⟩
  rintro (_|_|i)
  · exact h
  · exact k
  exact l

theorem D.map (h : E.V a) (k : E.V b) (l : E.V c) :
    D E (fun x => M.Map (a x) (b x) (c x)) := by
  refine ⟨F.func 0 1 2,fun x => push (a x) (push (b x) (env (c x))),?_,fun _ => F.funcH⟩
  rintro (_|_|i)
  · exact h
  · exact k
  exact l

theorem D.graph (h : E.V a) (k : E.V b) : D E (fun x => GraphOn M (a x) (b x)) :=
  two (R := GraphOn M) ⟨F.graphOn 1 0,env M.empty,fun _ _ => F.graphOnH⟩ h k

theorem D.get (h : E.V a) (k : E.V b) (l : E.V c) :
    D E (fun x => a x = IU611.get M (b x) (c x)) := by
  refine ⟨F.getAt 0 1 2,fun x => push (a x) (push (b x) (env (c x))),?_,fun _ => F.getH⟩
  rintro (_|_|i)
  · exact h
  · exact k
  exact l

theorem D.succ (h : E.V a) (k : E.V b) :
    D E (fun x => a x = M.succ (b x)) :=
  two (R := fun y i => y = M.succ i) ⟨F.next 1 0,env M.empty,fun _ _ => F.nextH⟩ h k

theorem D.power (h : E.V a) (k : E.V b) :
    D E (fun x => a x = M.power (b x)) := by
  refine D.congr (P := fun x => ∀ i, M.mem i (a x) ↔ M.sub i (b x)) ?_ ?_
  · apply D.all; exact (D.mem here (there h)).iff (D.sub here (there k))
  intro x
  exact ⟨fun hh => z.ext _ _ (fun i => (hh i).trans (z.power_spec ..).symm),
    fun eq i => by rw [eq,z.power_spec]⟩

theorem D.union (h : E.V a) (k : E.V b) :
    D E (fun x => a x = M.sUnion (b x)) := by
  refine D.congr (P := fun x => ∀ i, M.mem i (a x) ↔ ∃ j, M.mem j (b x) ∧ M.mem i j) ?_ ?_
  · apply D.all; apply D.iff (D.mem here (there h)); apply D.ex
    exact (D.mem here (there (there k))).and (D.mem (there here) here)
  intro x
  exact ⟨fun hh => z.ext _ _ (fun i => (hh i).trans (z.union_spec ..).symm),
    fun eq i => by rw [eq,z.union_spec]⟩

omit z in
theorem prev {t : α × M.obj → M.obj} (h : ∀ x y, t (x,y) = t (x,M.empty))
    (k : E.V (fun x => t (x,M.empty))) : E.plus.V t :=
  .inr ⟨_,k,funext fun x => h x.1 x.2⟩

macro "foStep" : tactic => `(tactic|
  first
    | apply D.ord | apply D.trans | apply D.sub | apply D.graph | apply D.map
    | apply D.edge | apply D.mem | apply D.op | apply D.succ | apply D.pair
    | apply D.power | apply D.union | apply D.get | apply D.eq
    | apply D.and | apply D.or | apply D.iff | apply D.ex | apply D.all | apply D.not
    | apply D.imp
    | assumption | exact root | exact here | apply Context.constant | apply prev (fun _ _ => rfl))

macro "fo" : tactic => `(tactic| repeat' foStep)


theorem separate (a : M.obj) {P : M.obj → Prop} (d : D (Context.base M) P) :
    ∃ b, ∀ x, M.mem x b ↔ M.mem x a ∧ P x := by
  obtain ⟨p,s,h⟩ := d.unary
  obtain ⟨b,k⟩ := z.separation p s a
  exact ⟨b,fun x => (k x).trans (and_congr Iff.rfl (h x))⟩

theorem replace (a : M.obj) {R : M.obj → M.obj → Prop}
    (d : D (Context.base M).plus (fun t => R t.1 t.2))
    (h : ∀ x, M.mem x a → ∃ y, R x y ∧ ∀ u, R x u → u = y) :
    ∃ b, ∀ y, M.mem y b ↔ ∃ x, M.mem x a ∧ R x y := by
  obtain ⟨p,s,hs⟩ := D.binary (R := R) d
  have k (x) (hx : M.mem x a) : ∃ y, p.holds M.mem (push y (push x s)) ∧
      ∀ u, p.holds M.mem (push u (push x s)) → u = y := by
    obtain ⟨y,hy,e⟩ := h x hx
    exact ⟨_,(hs _ _).mpr hy,fun _ hh => e _ ((hs _ _).mp hh)⟩
  obtain ⟨b,hb⟩ := z.replacement p s a k
  exact ⟨b,fun y => (hb _).trans (exists_congr fun x => and_congr Iff.rfl (hs x y))⟩

theorem buildGraph (a : M.obj) {R : M.obj → M.obj → Prop}
    (d : D (Context.base M).plus (fun t => R t.1 t.2))
    (h : ∀ x, M.mem x a → ∃ y, R x y ∧ ∀ u, R x u → u = y) :
    ∃ f, GraphOn M f a ∧ ∀ x, M.mem x a → R x (M.app f x) := by
  obtain ⟨b,hb⟩ := replace (R := R) a d h
  have ht (x) (hx : M.mem x a) : ∃ y, M.mem y b ∧ R x y := by
    obtain ⟨y,hy,_⟩ := h _ hx
    exact ⟨y,(hb _).mpr ⟨x,hx,hy⟩,hy⟩
  have hu x (hx : M.mem x a) y t (_ : M.mem y b) (_ : M.mem t b) (hy : R x y) (ht : R x t) :
      y = t := by
    obtain ⟨_,_,e⟩ := h x hx
    exact (e _ hy).trans (e _ ht).symm
  obtain ⟨f,hf,k⟩ := makeGraph (D.binary (R := R) d) ht hu
  exact ⟨f,graph hf,k⟩

theorem leastOrd {P : M.obj → Prop} (d : D (Context.base M) P)
    (h : ∃ x, M.Ordinal x ∧ P x) :
    ∃ x, M.Ordinal x ∧ P x ∧ ∀ y, M.mem y x → ¬ P y := by
  obtain ⟨u,hu,k⟩ := h
  obtain ⟨x,hx,h,hm⟩ := minimal d.unary (a := M.succ u) (x := u) (succMem.mpr (.inr rfl)) k
  have ho := succOrdinal hu
  exact ⟨x,memberOrd ho hx,h,fun y hy => hm y (ho.1 _ hx _ hy) hy⟩

end IU611.L
