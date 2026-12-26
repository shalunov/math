import IU11121Bits

/-! Three axioms proved on the quotient itself. The union name uses
intersections as actual common refinements of selected Borel events.
No supposition that the quotient satisfies ZFC enters these arguments. -/
open IU16410 Set
namespace IU11121.Forcing
open Syntax
variable {M : Sets.{0}} {P : Order M} {G : Set M.obj} {x b ν : M.obj}

theorem empty_quotient (laws : M.ZFC) (h : Generic P G) :
    ∃ z : h.Domain, ∀ w, ¬ h.mem w z := by
  refine ⟨h.name M.empty,?_⟩
  intro w m
  obtain ⟨a,t,_,e,_⟩ := (h.members _ _).mp m
  exact laws.empty_spec _ e

theorem pairing_quotient (laws : M.ZFC) (h : Generic P G) :
    ∀ x y : h.Domain, ∃ z, ∀ a, h.mem a z ↔ a = x ∨ a = y := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro u v
  obtain ⟨t,ht⟩ := h.nonempty
  let z := M.pair (M.ordered u t) (M.ordered v t)
  refine ⟨h.name z,?_⟩
  intro a
  rw [h.members]
  constructor
  · rintro ⟨w,s,_,m,rfl⟩
    rcases (laws.pair_spec _ _ _).mp m with e|e
    · exact Or.inl (congrArg h.name (first_field laws e))
    · exact Or.inr (congrArg h.name (first_field laws e))
  · rintro (rfl|rfl)
    · exact ⟨u,t,ht,(laws.pair_spec _ _ _).mpr (Or.inl rfl),rfl⟩
    · exact ⟨v,t,ht,(laws.pair_spec _ _ _).mpr (Or.inr rfl),rfl⟩

def twice (M : Sets.{0}) (a : M.obj) := M.sUnion (M.sUnion a)

theorem bound_first (laws : M.ZFC) {a t v : M.obj} (m : M.atPair a v t) :
    M.mem v (twice M a) := by
  apply (laws.union_spec _ _).mpr
  refine ⟨M.singleton v,(laws.union_spec _ _).mpr ?_,(singleton_iff laws _ _).mpr rfl⟩
  exact ⟨_,m,(laws.pair_spec _ _ _).mpr (Or.inl rfl)⟩

theorem bound_pair (laws : M.ZFC) {a x y : M.obj} (hx : M.mem x a) (hy : M.mem y a) :
    M.mem (M.ordered x y) (M.power (M.power a)) := by
  apply (laws.power_spec _ _).mpr
  intro p hp
  apply (laws.power_spec _ _).mpr
  intro t ht
  rcases (laws.pair_spec _ _ _).mp hp with h|h
  · rw [h] at ht
    exact ((singleton_iff laws _ _).mp ht).symm ▸ hx
  · rw [h] at ht
    rcases (laws.pair_spec _ _ _).mp ht with rfl|rfl
    · exact hx
    · exact hy

def unionEntry (M : Sets.{0}) (b z w r : M.obj) :=
  M.mem r b ∧ ∃ u p q, M.mem p b ∧ M.mem q b ∧ M.atPair z u p ∧
    M.atPair u w q ∧ M.sub r p ∧ M.sub r q

/-- The five existential variables have environment [q,p,u,r,w,t,b,z].
Bound the two fields of the output pair by a fifth union and the event
algebra, respectively. No external subsets are admitted as names. -/
theorem union_name (laws : M.ZFC) (b z : M.obj) :
    ∃ a, ∀ w r, M.atPair a w r ↔ unionEntry M b z w r := by
  let top := M.sUnion (M.pair (twice M (M.sUnion (twice M z))) b)
  let test := ex (ex (ex (ex (ex
    (both (ordered 4 3 5) (both (.mem 3 6)
      (both (.mem 1 6) (both (.mem 0 6) (both (entry 7 2 1)
        (both (entry 2 4 0) (both (subset 3 1) (subset 3 0))))))))))))
  obtain ⟨a,spec⟩ := laws.separation test (push b (fun _ => z)) (M.power (M.power top))
  refine ⟨a,?_⟩
  intro w r
  unfold IU16410.Sets.atPair
  rw [spec]
  simp only [test,holds_ex,holds_both,holds_ordered M _ laws,holds_entry M _ laws,
    subset,Formula.holds,push]
  constructor
  · rintro ⟨_,w',r',u,p,q,eq,hr,hp,hq,e,d,g,j⟩
    obtain rfl := first_field laws eq
    obtain rfl := second_field laws eq
    exact ⟨hr,u,p,q,hp,hq,e,d,g,j⟩
  · rintro ⟨hr,u,p,q,hp,hq,e,d,g,j⟩
    have hw : M.mem w (twice M (M.sUnion (twice M z))) := by
      apply bound_first laws (t := q)
      exact (laws.union_spec _ _).mpr ⟨u,bound_first laws e,d⟩
    refine ⟨bound_pair laws ?_ ?_,w,r,u,p,q,rfl,hr,hp,hq,e,d,g,j⟩
    · exact (laws.union_spec _ _).mpr ⟨_,(laws.pair_spec _ _ _).mpr (Or.inl rfl),hw⟩
    · exact (laws.union_spec _ _).mpr ⟨_,(laws.pair_spec _ _ _).mpr (Or.inr rfl),hr⟩

theorem union_quotient (laws : M.ZFC) (pr : Probability M x b ν)
    (h : Generic (randomOrder laws pr) G) :
    ∀ z : h.Domain, ∃ a, ∀ w, h.mem w a ↔ ∃ u, h.mem u z ∧ h.mem w u := by
  intro z
  refine Quotient.inductionOn z ?_
  intro c
  obtain ⟨a,s⟩ := union_name laws b c
  refine ⟨h.name a,?_⟩
  intro w
  rw [h.members]
  constructor
  · rintro ⟨v,r,hr,m,rfl⟩
    obtain ⟨_,u,p,q,hp,hq,e,d,rp,rq⟩ := (s v r).mp m
    exact ⟨h.name u,(h.members _ c).mpr ⟨u,p,lift_event laws pr h hr hp
      (agrees_sub laws pr rp),e,rfl⟩,(h.members _ u).mpr
      ⟨v,q,lift_event laws pr h hr hq (agrees_sub laws pr rq),d,rfl⟩⟩
  · rintro ⟨y,m,n⟩
    obtain ⟨u,p,hp,e,rfl⟩ := (h.members _ c).mp m
    obtain ⟨v,q,hq,d,rfl⟩ := (h.members _ u).mp n
    have mp : Positive M b ν p := h.valid _ hp
    have mq : Positive M b ν q := h.valid _ hq
    obtain ⟨r,ir⟩ := intersection laws p q
    exact ⟨v,r,(filter_cap laws pr h mp.1 mq.1 ir).mpr ⟨hp,hq⟩,
      (s v r).mpr ⟨cap_event laws pr.1 mp.1 mq.1 ir,u,p,q,mp.1,mq.1,e,d,
        fun _ hr => ((ir _).mp hr).1,fun _ hr => ((ir _).mp hr).2⟩,rfl⟩

#print axioms union_quotient
end IU11121.Forcing
