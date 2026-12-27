import Rank824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
open IU16410
namespace Brief824
universe u
variable {M : Sets.{u}}
namespace ZF
variable (h : ZF M)
include h

theorem minDiff {a b : M.obj} (ha : M.Ordinal a) (hb : M.Ordinal b) (bad : ¬ M.sub a b) :
    ∃ t, M.mem t a ∧ ¬ M.mem t b ∧ ∀ x, M.mem x t ↔ M.mem x a ∧ M.mem x b := by
  obtain ⟨S,spec⟩ := h.separation (Syntax.neg (.mem 0 1)) (fun _ => b) a
  have hs : ∀ x, M.mem x S ↔ M.mem x a ∧ ¬ M.mem x b := fun x => spec x
  have ne : S ≠ M.empty := by
    intro e
    apply bad
    intro x hx
    exact Classical.byContradiction fun n => h.ne_empty ((hs x).mpr ⟨hx,n⟩) e
  obtain ⟨t,ht,least⟩ := h.foundation S ne
  obtain ⟨hta,htb⟩ := (hs _).mp ht
  refine ⟨t,hta,htb,fun x => ⟨?_,?_⟩⟩
  · intro hx
    have xa := ha.1 _ hta _ hx
    exact ⟨xa,Classical.byContradiction fun n => least _ hx ((hs x).mpr ⟨xa,n⟩)⟩
  · rintro ⟨xa,xb⟩
    rcases ha.2.2 x t xa hta with e | e | e
    · exact False.elim (htb (e ▸ xb))
    · exact e
    · exact False.elim (htb (hb.1 _ xb _ e))

theorem compare {a b : M.obj} (ha : M.Ordinal a) (hb : M.Ordinal b) :
    a = b ∨ M.mem a b ∨ M.mem b a := by
  by_cases ab : M.sub a b
  · by_cases ba : M.sub b a
    · exact .inl (h.ext _ _ fun x => ⟨ab x,ba x⟩)
    · obtain ⟨t,ht,_,e⟩ := h.minDiff hb ha ba
      have et := h.ext t a fun x => (e x).trans ⟨And.right,fun xa => ⟨ab x xa,xa⟩⟩
      exact .inr (.inl (et ▸ ht))
  · obtain ⟨t,ht,nt,e⟩ := h.minDiff ha hb ab
    by_cases ba : M.sub b a
    · have et := h.ext t b fun x => (e x).trans ⟨And.right,fun xb => ⟨ba x xb,xb⟩⟩
      exact .inr (.inr (et ▸ ht))
    · obtain ⟨u,hu,_,f⟩ := h.minDiff hb ha ba
      have et := h.ext u t fun x => (f x).trans (and_comm.trans (e x).symm)
      exact False.elim (nt (et ▸ hu))

omit h in
theorem downward {a b : M.obj} (hb : M.Ordinal b) (ha : M.mem a b) : M.Ordinal a :=
  ⟨hb.2.1 _ ha,fun x hx => hb.2.1 x (hb.1 _ ha _ hx),
    fun x y hx hy => hb.2.2 x y (hb.1 _ ha _ hx) (hb.1 _ ha _ hy)⟩
end ZF

namespace Rank.F
open Syntax
def tr (a : Nat) : Formula :=
  .all (.imp (.mem 0 (a+1)) (.all (.imp (.mem 0 1) (.mem 0 (a+2)))))
def ordinal (a : Nat) : Formula :=
  both (tr a) (both (.all (.imp (.mem 0 (a+1)) (tr 0)))
    (.all (.all (.imp (.mem 1 (a+2)) (.imp (.mem 0 (a+2))
      (either (.eq 1 0) (either (.mem 1 0) (.mem 0 1))))))))
theorem tr_ok (v : Nat → M.obj) (a : Nat) :
    (tr a).holds M.mem v ↔ M.isTrans (v a) := by
  simp only [tr, all_ok, imp_ok, mem_ok, push, IU16410.Sets.isTrans, IU16410.Sets.sub]
theorem ordinal_ok (v : Nat → M.obj) (a : Nat) :
    (ordinal a).holds M.mem v ↔ M.Ordinal (v a) := by
  simp only [ordinal, both_ok, tr_ok, all_ok, imp_ok, mem_ok, either_ok, eq_ok,
    push, IU16410.Sets.Ordinal]
end Rank.F

namespace Rank
open Syntax
variable (h : ZF M) {X E : M.obj} (w : wf M X E)
include h w

theorem ordinal_values {g : M.obj} (cg : closed M X E g) :
    ∀ x, M.mem x X → ∀ r, M.atPair g x r → M.Ordinal r := by
  refine induction h w (fun x => ∀ r, M.atPair g x r → M.Ordinal r)
    (.all (.imp (cell 2 1 0) (F.ordinal 0))) (fun _ => g) ?_ ?_
  · intro x
    simp only [all_ok,imp_ok,cell_ok _ h,F.ordinal_ok,push]
  intro x _ ih r hr
  have tord : ∀ t, M.mem t r → M.Ordinal t := by
    intro t ht
    obtain ⟨y,s,hy,hs,e⟩ := ((cg _ _ hr).2 _).mp ht
    have so := ih y hy s hs
    exact e.elim (fun eq => eq.symm ▸ so) (ZF.downward so)
  refine ⟨?_,fun t ht => (tord t ht).1,fun t u ht hu => h.compare (tord t ht) (tord u hu)⟩
  intro t ht u hu
  obtain ⟨y,s,hy,hs,e⟩ := ((cg _ _ hr).2 _).mp ht
  refine ((cg _ _ hr).2 _).mpr ⟨y,s,hy,hs,.inr ?_⟩
  exact e.elim (fun eq => eq ▸ hu) (fun ts => (ih y hy s hs).1 _ ts _ hu)

def ranking (M : Sets.{u}) (X E G : M.obj) : Prop :=
  (∀ x, M.mem x X → ∃ r, M.atPair G x r) ∧
  (∀ x r, M.mem x X → M.atPair G x r → M.Ordinal r) ∧
  (∀ x r s, M.mem x X → M.atPair G x r → M.atPair G x s → r = s) ∧
  ∀ x y r s, M.mem x X → M.mem y X → M.atPair E x y →
    M.atPair G x r → M.atPair G y s → M.mem s r

theorem ordinal_rank : ∃ G, ranking M X E G := by
  obtain ⟨g,cg,tot,uni⟩ := ranks_exist h w
  refine ⟨g,tot,fun x r hx => ordinal_values h w cg x hx r,fun x a b _ => uni x a b,?_⟩
  intro x y r s _ hy xy xr ys
  exact ((cg _ _ xr).2 s).mpr ⟨y,s,⟨hy,xy⟩,ys,.inl rfl⟩

omit w in
theorem wf_of_rank {g : M.obj} (hg : ranking M X E g) : wf M X E := by
  intro S sub ne
  obtain ⟨V,hV⟩ := h.separation (someQ (both (.mem 0 2) (cell 3 0 1)))
    (push S (fun _ => g)) (M.sUnion (M.sUnion g))
  have v : ∀ r, M.mem r V ↔ ∃ x, M.mem x S ∧ M.atPair g x r := by
    intro r
    rw [hV]
    simp only [some_ok,both_ok,mem_ok,cell_ok _ h,push]
    exact ⟨And.right,fun e => ⟨by obtain ⟨x,_,a⟩ := e; exact h.bound a,e⟩⟩
  obtain ⟨a,ha⟩ := h.inhabited_of_ne ne
  obtain ⟨u,au⟩ := hg.1 a (sub _ ha)
  obtain ⟨r,hr,least⟩ := h.foundation V (h.ne_empty ((v u).mpr ⟨a,ha,au⟩))
  obtain ⟨x,hx,xr⟩ := (v r).mp hr
  refine ⟨x,hx,?_⟩
  intro y hy xy
  obtain ⟨s,ys⟩ := hg.1 y (sub _ hy)
  exact least _ (hg.2.2.2 x y r s (sub _ hx) (sub _ hy) xy xr ys) ((v s).mpr ⟨y,hy,ys⟩)

omit w in
theorem wf_iff_rank : wf M X E ↔ ∃ G, ranking M X E G :=
  ⟨ordinal_rank h,fun ⟨_,hg⟩ => wf_of_rank h hg⟩
end Rank
end Brief824
