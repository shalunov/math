import IU225Extract
open IU16410 IU823FO
noncomputable section
namespace IU225
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {A B : ListCode M} {w : Plan M} {x y p : N M} {g : Fn M}

namespace Plan
variable (w : Plan M)
def Active (A : ListCode M) (x : N M) := A.Pos x ∧ Has w.used (lo x)
def key (x : N M) := if Has w.full (lo x) then x else cp (lo x) 0
def image (A B : ListCode M) (x : N M) :=
  let q := w.dest (lo x)
  cp q (rank (w.tokens A q) (B.len q) (w.key x))
theorem active_code (A : ListCode M) :
    ∃ U, ∀ x : N M, Has U x ↔ w.Active A x :=
  ⟨_,collect_spec (P:=w.Active A) (by unfold Active ListCode.Pos ListCode.len Has; fd)⟩
theorem image_code (A B : ListCode M) : ∃ d, val M d = w.image A B := by
  apply code
  unfold image
  apply Num.cp
  · unfold dest; fd
  apply rank_def
  · apply tokens_def; unfold dest; fd
  · unfold ListCode.len dest; fd
  · unfold key Has; fd
theorem first : lo (w.key x) = lo x := by
  unfold key; split
  · rfl
  · exact lo_cp _ _
theorem block (A B : ListCode M) (x : N M) : lo (w.image A B x) = w.dest (lo x) :=
  lo_cp _ _
end Plan

namespace Weights
variable (t : Weights A B w)
omit t in
theorem stable (u : Perm A g) (h : w.Active A x) : w.Active A (g x) :=
  ⟨u.maps _ h.1,by rw [u.same _ h.1]; exact h.2⟩

omit t in
theorem slot (h : w.Active A x) :
    Has (w.tokens A (w.dest (lo x))) (w.key x) := by
  rw [w.tokens_iff,Plan.Slot,w.first]
  unfold Plan.key
  split
  next a => exact ⟨h.1,h.2,rfl,.inl a⟩
  next => exact ⟨A.start h.1.2.1,h.2,rfl,.inr (hi_cp _ _)⟩

include t
theorem maps (h : w.Active A x) : B.Pos (w.image A B x) :=
  let u := (t.assigned _ h.2).2.1
  (B.pos_pair _ _).mpr ⟨u,rank_lt (t.totals _ u) (slot h)⟩

theorem onto (h : B.Pos y) : ∃ x, w.Active A x ∧ w.image A B x = y := by
  obtain ⟨x,hx,v⟩ := rank_onto (t.totals _ h.2.1) h.2.2
  obtain ⟨u,l,e,k⟩ := (w.tokens_iff _ _ _).mp hx
  have j : w.key x = x := by
    unfold Plan.key; split
    · rfl
    next a => rw [← k.resolve_left a]; exact u.1
  refine ⟨x,⟨u,l⟩,?_⟩
  simp only [Plan.image,j,e,v,h.1]

theorem kernel (hx : w.Active A x) (hy : w.Active A y)
    (e : w.image A B x = w.image A B y) : w.key x = w.key y := by
  obtain ⟨l,u⟩ := cp_inj e
  have a := slot hx
  rw [l] at a u
  exact rank_inj (t.totals _ (t.assigned _ hy.2).2.1) a (slot hy) u

theorem same (hx : w.Active A x) (hy : w.Active A y)
    (e : w.image A B x = w.image A B y) : lo x = lo y :=
  (w.first (x:=x)).symm.trans ((congrArg lo (t.kernel hx hy e)).trans w.first)

theorem respect (u : Perm A g) (hx : w.Active A x) (hy : w.Active A y)
    (e : w.image A B x = w.image A B y) : w.image A B (g x) = w.image A B (g y) := by
  have l := t.same hx hy e
  have k := t.kernel hx hy e
  by_cases a : Has w.full (lo y)
  · simp only [Plan.key,l,a,ite_true] at k
    rw [k]
  simp only [Plan.image,Plan.key,u.same _ hx.1,u.same _ hy.1,l,ite_eq_right a]

/-- The induced permutation uses unique specification on the fibres.
No representative of an unordered block is chosen. -/
theorem liftPerm (u : Perm A g) :
    ∃ h, Perm B h ∧ ∀ x, w.Active A x → w.image A B (g x) = h (w.image A B x) := by
  let h := fun y => pick (0 : N M) fun z => ∃ x, w.Active A x ∧
    w.image A B x = y ∧ w.image A B (g x) = z
  have law (x) (a : w.Active A x) : w.image A B (g x) = h (w.image A B x) := by
    symm; unfold h; apply pick_spec
    · exact ⟨x,a,rfl,rfl⟩
    rintro z ⟨i,hi,l,rfl⟩
    exact t.respect u hi a l
  obtain ⟨b,v,left,right⟩ := u.inverse
  refine ⟨h,⟨?_,?_,?_,?_,?_⟩,law⟩
  · obtain ⟨r,hr⟩ := u.coded.repr
    obtain ⟨d,hd⟩ := w.image_code A B
    unfold h; rw [hr,← hd]; apply graph_exists; apply Num.pick
    unfold Plan.Active ListCode.Pos ListCode.len Has; fd
  · intro y hy
    obtain ⟨i,a,rfl⟩ := t.onto hy
    rw [← law i a]; exact t.maps (stable u a)
  · intro y hy
    obtain ⟨i,a,rfl⟩ := t.onto hy
    rw [← law i a,w.block,w.block,u.same _ a.1]
  · intro y z hy hz e
    obtain ⟨i,a,rfl⟩ := t.onto hy
    obtain ⟨j,c,rfl⟩ := t.onto hz
    rw [← law i a,← law j c] at e
    have l := t.respect v (stable u a) (stable u c) e
    rwa [left _ a.1,left _ c.1] at l
  · intro y hy
    obtain ⟨i,a,rfl⟩ := t.onto hy
    refine ⟨_,t.maps (stable v a),?_⟩
    rw [← law _ (stable v a),right _ a.1]

theorem allocate : ∃ U d, Match A B U d := by
  obtain ⟨U,hu⟩ := w.active_code A
  obtain ⟨d,hd⟩ := w.image_code A B
  refine ⟨U,d,⟨fun x h => ((hu _).mp h).1,
    fun g v x h => (hu _).mpr (stable v ((hu _).mp h)),?_,?_,?_,?_,?_⟩⟩
  · intro x h; rw [hd]; exact t.maps ((hu _).mp h)
  · intro x h; rw [hd,w.block]; exact (t.assigned _ ((hu _).mp h).2).2.2
  · intro y h
    obtain ⟨x,a,e⟩ := t.onto h
    exact ⟨_,(hu _).mpr a,by rw [hd,e]⟩
  · intro y h
    obtain ⟨x,a,e⟩ := t.onto h
    apply row_small (A:=A) (p:=lo x)
    rintro i ⟨hi,v⟩
    rw [hd] at v
    have l := (hu i).mp hi
    exact ⟨l.1,t.same l a (v.trans e.symm)⟩
  · intro g v
    obtain ⟨h,u,k⟩ := t.liftPerm v
    exact ⟨h,u,fun x hx => by rw [hd]; exact k x ((hu _).mp hx)⟩

end Weights

theorem matching_iff_weights (A B : ListCode M) :
    (∃ U d, Match A B U d) ↔ ∃ w, Weights A B w :=
  ⟨fun ⟨_,_,h⟩ => h.extract,fun ⟨_,h⟩ => h.allocate⟩

end IU225
