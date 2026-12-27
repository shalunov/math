import TupleMetric16410
/-! The coordinate embeddings are actual internal graphs. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
noncomputable section
namespace IU16410.Stage
open ZFCModel DouchaRoster
variable {M : ZFCModel.{0}} {G H J : GroupCode M} {p x d e k : M.obj}

def Isometric (G H : GroupCode M) (d e : M.obj) :=
  ∃ f, Hom G H f ∧ ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
    ∀ q : Radius M, q.small d x y ↔ q.small e (M.app f x) (M.app f y)

theorem Isometric.comp {r} (a : Isometric G H d e) (b : Isometric H J e r) :
    Isometric G J d r := by
  obtain ⟨f,h,j⟩ := a
  obtain ⟨g,l,s⟩ := b
  obtain ⟨u,m,v⟩ := M.func G.carrier J.carrier (fun x => M.ev g (M.ev f x))
    (by stage16410) (fun _ hx => ev_mem l.1 (ev_mem h.1 hx))
  have eq (x) (a : M.mem x G.carrier) : M.app u x=M.app g (M.app f x) := by
    rw [←ev_map m a,v _ a,ev_map h.1 a,ev_map l.1 (h.1.2 _ a).1]
  refine ⟨u,⟨m,?_,?_⟩,?_⟩
  · rw [eq _ G.unit_mem,h.2.1,l.2.1]
  · intro x y a b
    have t := Point.pm (G := G) ⟨x,a⟩ ⟨y,b⟩
    rw [eq _ t,eq _ a,eq _ b,h.2.2 x y a b,l.2.2 _ _ (h.1.2 _ a).1 (h.1.2 _ b).1]
  · intro x y a b q
    rw [eq _ a,eq _ b]
    exact (j _ _ a b q).trans (s _ _ (h.1.2 _ a).1 (h.1.2 _ b).1 q)

namespace Family
variable {D : Family M} {S : D.Space}

open Classical in
theorem axis (h : M.mem p D.I) (a : M.mem x (dom M p)) :
    ∃ z, D.Good z ∧ M.ev z p=x ∧ ∀ i, M.mem i D.I → ¬i=p → M.ev z i=unit M i := by
  let r (i : M.obj) := if i=p then x else unit M i
  have defr : DF (singleC M) r := by
    apply DF.graph
    have w : DP (bindC (singleC M)) (fun z =>
        (z.1=p ∧ z.2=x) ∨ (¬z.1=p ∧ z.2=unit M z.1)) := by stage16410
    apply w.congr
    intro z
    by_cases y : z.1=p <;> simp [r,y]
  obtain ⟨z,g,t⟩ := D.value r defr (fun i u => by
    by_cases l : i=p
    · subst i;simpa [r] using a
    · simpa [r,l] using D.unit_in u) (M.finite_single p)
    (fun i _ n => ite_eq_right (fun e => n ((M.singleton_iff_mem i p).mpr e)))
  exact ⟨z,g,(t _ h).trans (ite_eq_left rfl),fun i u n => (t _ u).trans (ite_eq_right n)⟩

theorem Table.axis_iso (T : Table S) (g : S.Codes e)
    (h : M.mem (Diagram M G.carrier G.mul G.id G.inv d) D.I) :
    Isometric G T.group d e := by
  let p := Diagram M G.carrier G.mul G.id G.inv d
  obtain ⟨c,v,u,_,w⟩ := decode G d
  obtain ⟨R,r⟩ := M.defineRel G.carrier S.C (fun x z => M.ev z p=x ∧
    ∀ i, M.mem i D.I → ¬i=p → M.ev z i=unit M i) (by stage16410)
  obtain ⟨f,m,t⟩ := select r fun x a => by
    obtain ⟨z,b,l,q⟩ := axis h (c.symm ▸ a)
    exact ⟨z,(S.spec _).mpr b,l,q⟩
  refine ⟨f,⟨m,?_,?_⟩,?_⟩
  · apply Table.ext (m.2 _ G.unit_mem).1 T.h1
    intro i j
    rw [T.e1 i j]
    by_cases eq : i=p
    · subst i;exact (t _ G.unit_mem).1.trans u.symm
    exact (t _ G.unit_mem).2 i j eq
  · intro x y a b
    have o : M.mem (G.prod x y) G.carrier := Point.pm (G := G) ⟨x,a⟩ ⟨y,b⟩
    apply Table.ext (m.2 _ o).1 (T.prod_mem (m.2 _ a).1 (m.2 _ b).1)
    intro i j
    rw [T.em _ _ (m.2 _ a).1 (m.2 _ b).1 i j]
    by_cases eq : i=p
    · subst i
      rw [(t _ o).1,(t _ a).1,(t _ b).1,mulAt_eq v a b]
    obtain ⟨H,_,_,ev,id,_,_⟩ := D.decode_at j
    rw [(t _ o).2 i j eq,(t _ a).2 i j eq,(t _ b).2 i j eq,id,mulAt_eq ev H.unit_mem H.unit_mem]
    exact (H.unit_law _ H.unit_mem).1.symm
  · intro x y a b q
    apply Iff.trans _ (g _ _ (m.2 _ a).1 (m.2 _ b).1 q).symm
    constructor
    · intro hit i j
      by_cases eq : i=p
      · subst i
        rw [(t _ a).1,(t _ b).1,w];exact hit
      obtain ⟨H,_,_,_,id,_,l⟩ := D.decode_at j
      rw [(t _ a).2 i j eq,(t _ b).2 i j eq,id]
      exact l.diag _ H.unit_mem _
    · intro hit
      have z := hit p h
      rw [(t _ a).1,(t _ b).1] at z
      exact w ▸ z

theorem combined (D : Family M) (hk : M.InfiniteCard k)
    (si : M.AtMost D.I k) (sa : M.AtMost D.A k) :
    ∃ (H : GroupCode M) (t e : M.obj), BiMetric H t e ∧ M.AtMost H.carrier k ∧
      ∀ (G : GroupCode M) (d : M.obj), M.mem (Diagram M G.carrier G.mul G.id G.inv d) D.I →
        Isometric G H d e := by
  obtain ⟨S⟩ := D.space_exists
  obtain ⟨T⟩ := S.table
  obtain ⟨t,e,m,g⟩ := T.metric
  exact ⟨T.group,t,e,m,S.small hk si sa,fun _ _ => T.axis_iso g⟩
end Family
end IU16410.Stage
