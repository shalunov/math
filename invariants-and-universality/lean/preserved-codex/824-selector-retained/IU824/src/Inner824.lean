import Ordinal824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
open IU16410
namespace Brief824
universe u v
variable {N : Sets.{u}} {M : Sets.{v}}

/-- A membership inclusion whose image is closed under members. Neither
ambient membership structure is assumed externally well-founded. -/
structure Inner (N : Sets.{u}) (M : Sets.{v}) where
  inside : ZF N
  outside : ZF M
  i : N.obj → M.obj
  mem : ∀ x y, M.mem (i x) (i y) ↔ N.mem x y
  back : ∀ y t, M.mem t (i y) → ∃ x, i x = t

namespace Inner
variable (j : Inner N M)

theorem unpack {X : N.obj} {b : M.obj} (e : M.mem b (j.i X)) :
    ∃ a, N.mem a X ∧ j.i a = b := by
  obtain ⟨a,rfl⟩ := j.back _ _ e
  exact ⟨a,(j.mem ..).mp e,rfl⟩

theorem inj {a b : N.obj} (e : j.i a = j.i b) : a = b :=
  j.inside.ext _ _ fun t => by rw [← j.mem t a, ← j.mem t b, e]

theorem empty : j.i N.empty = M.empty := by
  apply j.outside.ext
  intro t
  constructor
  · intro ht
    obtain ⟨x,hx,_⟩ := j.unpack ht
    exact False.elim (j.inside.empty_spec x hx)
  · exact fun ht => False.elim (j.outside.empty_spec _ ht)

theorem pair (a b : N.obj) : j.i (N.pair a b) = M.pair (j.i a) (j.i b) := by
  apply j.outside.ext
  intro t
  rw [j.outside.pair_spec]
  constructor
  · intro ht
    obtain ⟨x,hx,rfl⟩ := j.unpack ht
    exact ((j.inside.pair_spec ..).mp hx).imp (congrArg j.i) (congrArg j.i)
  · rintro (rfl | rfl)
    · exact (j.mem ..).mpr ((j.inside.pair_spec ..).mpr (.inl rfl))
    · exact (j.mem ..).mpr ((j.inside.pair_spec ..).mpr (.inr rfl))

theorem union (a : N.obj) : j.i (N.sUnion a) = M.sUnion (j.i a) := by
  apply j.outside.ext
  intro t
  rw [j.outside.union_spec]
  constructor
  · intro ht
    obtain ⟨x,hx,rfl⟩ := j.unpack ht
    obtain ⟨b,hb,xb⟩ := (j.inside.union_spec ..).mp hx
    exact ⟨_,(j.mem ..).mpr hb,(j.mem ..).mpr xb⟩
  · rintro ⟨b,hb,xb⟩
    obtain ⟨z,hz,rfl⟩ := j.unpack hb
    obtain ⟨x,hx,rfl⟩ := j.unpack xb
    exact (j.mem ..).mpr ((j.inside.union_spec ..).mpr ⟨z,hz,hx⟩)

theorem succ (a : N.obj) : j.i (N.succ a) = M.succ (j.i a) := by
  simp only [Sets.succ,Sets.singleton,j.union,j.pair]
theorem ordered (a b : N.obj) : j.i (N.ordered a b) = M.ordered (j.i a) (j.i b) := by
  simp only [Sets.ordered,Sets.singleton,j.pair]
theorem at_pair (g x y : N.obj) :
    M.atPair (j.i g) (j.i x) (j.i y) ↔ N.atPair g x y := by
  simp only [Sets.atPair,← j.ordered,j.mem]
theorem unpair {g x : N.obj} {t : M.obj} (e : M.atPair (j.i g) (j.i x) t) :
    ∃ r, N.atPair g x r ∧ j.i r = t := by
  have et := j.outside.bound e
  rw [← j.union, ← j.union] at et
  obtain ⟨r,_,rfl⟩ := j.unpack et
  exact ⟨r,(j.at_pair ..).mp e,rfl⟩

theorem transitive {a : N.obj} (ha : N.isTrans a) : M.isTrans (j.i a) := by
  intro b hb c hc
  obtain ⟨y,hy,rfl⟩ := j.unpack hb
  obtain ⟨z,hz,rfl⟩ := j.unpack hc
  exact (j.mem ..).mpr (ha _ hy _ hz)
theorem ordinal {a : N.obj} (ha : N.Ordinal a) : M.Ordinal (j.i a) := by
  refine ⟨j.transitive ha.1,?_,?_⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := j.unpack ht
    exact j.transitive (ha.2.1 x hx)
  · intro t u ht hu
    obtain ⟨x,hx,rfl⟩ := j.unpack ht
    obtain ⟨y,hy,rfl⟩ := j.unpack hu
    exact (ha.2.2 _ _ hx hy).imp (congrArg j.i) (Or.imp (j.mem ..).mpr (j.mem ..).mpr)

/-- The very same graph ranks the very same relation in the outer universe. -/
theorem ranking {X E g : N.obj} (hg : Rank.ranking N X E g) :
    Rank.ranking M (j.i X) (j.i E) (j.i g) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := j.unpack ht
    obtain ⟨s,hs⟩ := hg.1 x hx
    exact ⟨_,(j.at_pair ..).mpr hs⟩
  · intro t r ht tr
    obtain ⟨x,hx,rfl⟩ := j.unpack ht
    obtain ⟨s,hs,rfl⟩ := j.unpair tr
    exact j.ordinal (hg.2.1 x s hx hs)
  · intro t r s ht tr ts
    obtain ⟨x,hx,rfl⟩ := j.unpack ht
    obtain ⟨a,ha,rfl⟩ := j.unpair tr
    obtain ⟨b,hb,rfl⟩ := j.unpair ts
    exact congrArg j.i (hg.2.2.1 x a b hx ha hb)
  · intro t u r s ht hu tu tr us
    obtain ⟨x,hx,rfl⟩ := j.unpack ht
    obtain ⟨y,hy,rfl⟩ := j.unpack hu
    obtain ⟨a,ha,rfl⟩ := j.unpair tr
    obtain ⟨b,hb,rfl⟩ := j.unpair us
    exact (j.mem ..).mpr (hg.2.2.2 x y a b hx hy ((j.at_pair ..).mp tu) ha hb)

theorem wf_iff (X E : N.obj) :
    Rank.wf M (j.i X) (j.i E) ↔ Rank.wf N X E := by
  constructor
  · intro w S sub ne
    have sub' : M.sub (j.i S) (j.i X) := by
      intro t ht
      obtain ⟨x,hx,rfl⟩ := j.unpack ht
      exact (j.mem ..).mpr (sub x hx)
    obtain ⟨t,ht,least⟩ := w _ sub' (fun e => ne (j.inj (e.trans j.empty.symm)))
    obtain ⟨x,hx,rfl⟩ := j.unpack ht
    exact ⟨x,hx,fun y hy xy => least _ ((j.mem ..).mpr hy) ((j.at_pair ..).mpr xy)⟩
  · intro w
    obtain ⟨g,hg⟩ := Rank.ordinal_rank j.inside w
    exact Rank.wf_of_rank j.outside (j.ranking hg)
end Inner

namespace ZF
variable (h : ZF M)
include h

theorem no_loop (a : M.obj) : ¬ M.mem a a := by
  intro loop
  have aux : M.mem a (M.singleton a) := (h.pair_spec ..).mpr (.inl rfl)
  obtain ⟨t,ht,n⟩ := h.foundation _ (h.ne_empty aux)
  have eq := ((h.pair_spec ..).mp ht).elim id id
  subst t
  exact n _ loop aux

theorem omega_induction (P : M.obj → Prop) (p : Formula) (s : Nat → M.obj)
    (hP : ∀ x, p.holds M.mem (push x s) ↔ P x) (base : P M.empty)
    (step : ∀ a, M.mem a M.omega → P a → P (M.succ a)) :
    ∀ a, M.mem a M.omega → P a := by
  obtain ⟨S,hS⟩ := h.separation p s M.omega
  have hs : ∀ x, M.mem x S ↔ M.mem x M.omega ∧ P x := by
    intro x
    rw [hS,hP]
  have ind : M.inductiveSet S := by
    refine ⟨(hs _).mpr ⟨h.infinity.1.1,base⟩,?_⟩
    intro a ha
    obtain ⟨n,u⟩ := (hs _).mp ha
    exact (hs _).mpr ⟨h.infinity.1.2 a n,step a n u⟩
  exact fun a ha => ((hs a).mp (h.infinity.2 S ind a ha)).2

theorem succ_iff (a x : M.obj) : M.mem x (M.succ a) ↔ x = a ∨ M.mem x a := by
  rw [Sets.succ,h.union_spec]
  constructor
  · rintro ⟨u,hu,ht⟩
    rcases (h.pair_spec ..).mp hu with e | e
    · exact .inr (e ▸ ht)
    · rw [e] at ht
      exact .inl (((h.pair_spec ..).mp ht).elim id id)
  · rintro (e | e)
    · exact ⟨_,(h.pair_spec ..).mpr (.inr rfl),(h.pair_spec ..).mpr (.inl e)⟩
    · exact ⟨_,(h.pair_spec ..).mpr (.inl rfl),e⟩

theorem succ_ord {x : M.obj} (hx : M.Ordinal x) : M.Ordinal (M.succ x) := by
  have oa : ∀ a, M.mem a (M.succ x) → M.Ordinal a := by
    intro a ha
    rcases (h.succ_iff ..).mp ha with rfl | e
    · exact hx
    · exact downward hx e
  refine ⟨?_,fun a ha => (oa _ ha).1,fun a b ha hb => h.compare (oa _ ha) (oa _ hb)⟩
  intro a ha b hb
  apply (h.succ_iff ..).mpr
  rcases (h.succ_iff ..).mp ha with rfl | e
  · exact .inr hb
  · exact .inr (hx.1 _ e _ hb)

theorem omega_ord : M.Ordinal M.omega := by
  have o : ∀ x, M.mem x M.omega → M.Ordinal x := by
    refine h.omega_induction M.Ordinal (Rank.F.ordinal 0) (fun _ => M.omega)
      (fun _ => Rank.F.ordinal_ok ..) ?_ (fun _ _ => h.succ_ord)
    exact ⟨fun _ a => False.elim (h.empty_spec _ a),fun _ a => False.elim (h.empty_spec _ a),
      fun _ _ a => False.elim (h.empty_spec _ a)⟩
  refine ⟨?_,fun a ha => (o _ ha).1,fun a b ha hb => h.compare (o _ ha) (o _ hb)⟩
  refine h.omega_induction (fun x => M.sub x M.omega)
    (.all (.imp (.mem 0 1) (.mem 0 2))) (fun _ => M.omega) (fun _ => Iff.rfl)
    (fun _ a => False.elim (h.empty_spec _ a)) ?_
  intro a ha sub x hx
  rcases (h.succ_iff ..).mp hx with rfl | hx
  · exact ha
  · exact sub _ hx
end ZF

namespace Inner
variable (j : Inner N M)
theorem omega : j.i N.omega = M.omega := by
  have ind : M.inductiveSet (j.i N.omega) := by
    refine ⟨by rw [← j.empty]; exact (j.mem ..).mpr j.inside.infinity.1.1,?_⟩
    intro t ht
    obtain ⟨x,hx,rfl⟩ := j.unpack ht
    rw [← j.succ]
    exact (j.mem ..).mpr (j.inside.infinity.1.2 _ hx)
  rcases j.outside.compare (j.ordinal j.inside.omega_ord) j.outside.omega_ord with e | e | e
  · exact e
  · exact False.elim (j.outside.no_loop _ (j.outside.infinity.2 _ ind _ e))
  · obtain ⟨a,ha,eq⟩ := j.unpack e
    have ia : N.inductiveSet a := by
      refine ⟨(j.mem ..).mp ?_,?_⟩
      · rw [eq,j.empty]
        exact j.outside.infinity.1.1
      intro x hx
      apply (j.mem ..).mp
      rw [j.succ,eq]
      exact j.outside.infinity.1.2 _ (eq ▸ (j.mem ..).mpr hx)
    exact False.elim (j.inside.no_loop _ (j.inside.infinity.2 _ ia _ ha))
end Inner
end Brief824
