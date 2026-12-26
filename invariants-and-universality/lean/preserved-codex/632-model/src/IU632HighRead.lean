import IU632Pattern

/-! Transfer the common row constants to actual ordered injective tuples
with at most two quotient entries. -/
open IU16410 IU823FO
namespace InvariantsUniversality.Chapter6.InternalJ
open Classical
universe u
variable {M : Model.{u}} {n : N M} {κ R t u i : M.obj}
set_option maxHeartbeats 800000

/-- The first hole retains the label κ. Every other hole receives the
second label. Fixed ordinal entries remain unchanged. -/
private theorem label_slots (h : Pattern n κ t) (i : M.obj) :
    ∃ a, Slot M n (M.succ (M.succ κ)) a ∧ ∀ j, M.mem j n.v →
      read M a j = if read M t j = κ ∧ j ≠ i then M.succ κ else read M t j := by
  let f := fun j => if read M t j = κ ∧ j ≠ i then M.succ κ else read M t j
  have d : V (base M) f := by
    apply V.ite _ (V.const _) ((V.const t).rd (V.root M))
    fo
  have m (j) (hj : M.mem j n.v) : M.mem (f j) (M.succ (M.succ κ)) := by
    apply (mem_succ _ _ _).mpr
    unfold f
    split
    · exact .inr rfl
    · exact .inl (h.1.entry hj).1
  obtain ⟨a,ha,e⟩ := graph_exists_on n.v (B:=fun z => M.mem z (M.succ (M.succ κ))) d m
  exact ⟨a,ha,fun j hj => read_spec ha (e j hj)⟩

private theorem hole_values (hr : full M.mem R (quot M)) (h : High n κ t)
    (hi : Hole n κ t i) (hu : Respects n κ R t u) :
    ∃ x y, M.mem x R ∧ M.mem y R ∧ x ≠ y ∧ read M u i = leftTag M x ∧
      ∀ j, Hole n κ t j → j ≠ i → read M u j = leftTag M y := by
  obtain ⟨x,hx,ex⟩ := hu.free hi
  by_cases b : ∃ j, Hole n κ t j ∧ j ≠ i
  · obtain ⟨j,hj,ne⟩ := b
    obtain ⟨y,hy,ey⟩ := hu.free hj
    refine ⟨x,y,hx,hy,?_,ex,?_⟩
    · intro e
      exact ne (hu.1.2 j i hj.1 hi.1 (by rw [ey,ex,e]))
    intro k hk nk
    have e : k = j := Classical.byContradiction fun d =>
      h.2 ⟨i,j,k,hi,hj,hk,ne.symm,nk.symm,fun e => d e.symm⟩
    rwa [e]
  obtain ⟨y,hy,ne⟩ := full_other hr x
  exact ⟨x,y,hx,hy,ne,ex,fun j hj ne => (b ⟨j,hj,ne⟩).elim⟩

private theorem as_fill {a : M.obj} (hr : full M.mem R (quot M))
    (h : High n κ t) (hi : Hole n κ t i)
    (e : ∀ j, M.mem j n.v →
      read M a j = if read M t j = κ ∧ j ≠ i then M.succ κ else read M t j)
    (hu : Respects n κ R t u) :
    ∃ x y, M.mem x R ∧ M.mem y R ∧ x ≠ y ∧ u = fill n κ a x y := by
  obtain ⟨x,y,hx,hy,ne,ex,ey⟩ := hole_values hr h hi hu
  have w : Slot M n (tagged M R κ) u := hu.1.1
  have values (j) (hj : M.mem j n.v) :
      read M u j = entry M κ x y (read M a j) := by
    rw [e j hj]
    unfold entry
    by_cases free : read M t j = κ
    · by_cases b : j = i
      · subst j
        simp only [ex,free,ne_eq,not_true_eq_false,and_false,ite_false,ite_true]
      have d : M.succ κ ≠ κ := fun eq =>
        mem_irrefl M κ (by have h := (mem_succ M κ κ).mpr (.inr rfl); rwa [eq] at h)
      rw [ey j ⟨hj,free⟩ b,ite_eq_left (And.intro free b),ite_eq_right d,ite_eq_left rfl]
    have d : read M t j ≠ M.succ κ := fun eq =>
      mem_irrefl M _ (eq ▸ (h.1.1.entry hj).1)
    have b : ¬ (read M t j = κ ∧ j ≠ i) := fun p => free p.1
    rw [hu.fixed hj free,ite_eq_right b,ite_eq_right free,ite_eq_right d]
  refine ⟨x,y,hx,hy,ne,M.ext _ _ fun p => ?_⟩
  rw [fill_spec]
  constructor
  · intro hp
    obtain ⟨j,z,hj,_,op⟩ := w.1 p hp
    have hz := read_spec w (show app M.mem u j z from ⟨p,hp,op⟩)
    exact ⟨j,hj,by rw [(op_iff M _ _ _).mp op,← hz,values j hj]⟩
  · rintro ⟨j,hj,rfl⟩
    rw [← values j hj]
    exact (w.entry hj).2

theorem high_read (ad : AD M) {κ : M.obj} (hk : M.Ordinal κ) (hz : M.mem M.empty κ)
    (n : N M) (W : M.obj) :
    ∃ R, full M.mem R (quot M) ∧ ∀ t, High n κ t →
      ∀ u v, Respects n κ R t u → Respects n κ R t v →
        project M κ (read M W u) = project M κ (read M W v) := by
  obtain ⟨R,hr,c⟩ := high_constants ad hk hz n W
  refine ⟨R,hr,?_⟩
  intro t h u v hu hv
  by_cases b : ∃ i, Hole n κ t i
  · obtain ⟨i,hi⟩ := b
    obtain ⟨a,ha,e⟩ := label_slots h.1 i
    obtain ⟨_,_,constant⟩ := c a ha
    obtain ⟨x,y,hx,hy,d,rfl⟩ := as_fill hr h hi e hu
    obtain ⟨p,q,hp,hq,f,rfl⟩ := as_fill hr h hi e hv
    exact (constant x y hx hy d).trans (constant p q hp hq f).symm
  have eq : u = v := tuple_eq hu.1 hv.1 fun i hi => by
    have d : read M t i ≠ κ := fun e => b ⟨i,hi,e⟩
    rw [hu.fixed hi d,hv.fixed hi d]
  rw [eq]

end InvariantsUniversality.Chapter6.InternalJ
