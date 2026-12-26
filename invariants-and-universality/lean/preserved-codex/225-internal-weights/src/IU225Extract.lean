import IU225Blocks
open IU16410 IU823FO
noncomputable section
namespace IU225
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {A B : ListCode M} {U d : M.obj} {x y z p q : N M}

theorem countOfBijection (s : M.obj) (n q : N M) (d : M.obj)
    (h : ∀ x : N M, Has s x → lo (val M d x) = q ∧ hi (val M d x) < n ∧
      cp (lo (val M d x)) (hi (val M d x)) = val M d x)
    (inj : ∀ x y : N M, Has s x → Has s y → val M d x = val M d y → x = y)
    (onto : ∀ i : N M, i < n → ∃ x : N M, Has s x ∧ val M d x = cp q i) :
    Count s n := by
  let f := fun i => pick (0 : N M) fun x => Has s x ∧ val M d x = cp q i
  have spec (i) (hi : i < n) : Has s (f i) ∧ val M d (f i) = cp q i := by
    obtain ⟨x,hx,v⟩ := onto i hi
    have e : f i = x := pick_spec (p:=fun x => Has s x ∧ val M d x = cp q i)
      ⟨hx,v⟩ fun y t => inj _ _ t.1 hx (t.2.trans v.symm)
    rw [e]; exact ⟨hx,v⟩
  obtain ⟨e,k⟩ := code (f:=f) (by unfold f; apply Num.pick; unfold Has; fd)
  refine ⟨e,?_⟩
  unfold Lists; rw [k]
  refine ⟨fun i hi => (spec i hi).1,?_,?_⟩
  · intro i j hi hj w
    exact (cp_inj ((spec i hi).2.symm.trans
      ((congrArg (val M d) w).trans (spec j hj).2))).2
  · intro x hx
    obtain ⟨a,b,c⟩ := h x hx
    refine ⟨_,b,inj _ _ (spec _ b).1 hx ?_⟩
    rw [(spec _ b).2,← a,c]

namespace Match
variable (t : Match A B U d)
include t

theorem across (hx : Has U x) (hy : A.Pos y) (l : lo x = lo y) :
    Has U y ∧ lo (val M d y) = lo (val M d x) := by
  have g := swapPerm (t.sub x hx) hy l
  obtain ⟨h,w,e⟩ := t.equiv _ g
  have v := t.stable _ g _ hx
  have r := e _ hx
  rw [flip_l] at v r
  exact ⟨v,(congrArg lo r).trans (w.same _ (t.maps x hx))⟩

/-- This also applies when y belongs to a different row. -/
theorem collision (hx : Has U x) (hy : Has U y) (ne : x ≠ y)
    (e : val M d x = val M d y) (hz : A.Pos z) (l : lo x = lo z) :
    val M d z = val M d x := by
  by_cases yz : y = z
  · exact yz ▸ e.symm
  obtain ⟨h,_,r⟩ := t.equiv _ (swapPerm (t.sub x hx) hz l)
  have a := r x hx
  have b := r y hy
  rw [flip_l,e] at a
  rw [show flipAt x z y = y by simp [flipAt,Ne.symm ne,yz]] at b
  exact a.trans (b.symm.trans e.symm)

omit t in
def Wide (A : ListCode M) (d : M.obj) (p : N M) :=
  ∃ z : N M, A.Pos z ∧ lo z = p ∧ val M d z ≠ val M d (cp p 0)

theorem exclusive (hx : Has U x) (hy : Has U y) (w : Wide A d (lo x))
    (e : val M d x = val M d y) : x = y := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨z,hz,l,v⟩ := w
  exact v ((t.collision hx hy ne e hz l.symm).trans
    (t.collision hx hy ne e (A.start (t.sub x hx).2.1) (lo_cp _ _).symm).symm)

theorem dichotomy (hp : Has U (cp p 0)) :
    (∀ x, A.Pos x → lo x = p → val M d x = val M d (cp p 0)) ∨
    (∀ x y, A.Pos x → lo x = p → Has U y → val M d x = val M d y → x = y) := by
  by_cases h : Wide A d p
  · right; intro x y hx l hy e
    exact t.exclusive (t.across hp hx ((lo_cp _ _).trans l.symm)).1 hy (l.symm ▸ h) e
  left; intro x hx l
  exact Classical.byContradiction fun ne => h ⟨x,hx,l,ne⟩

omit t in
def Keep (M : Model.{u}) (U d : M.obj) (p : N M) :=
  Has U (cp p 0) ∧ ∀ j : N M, Has U (cp j 0) →
    val M d (cp j 0) = val M d (cp p 0) → p ≤ j

omit t in
theorem keep_exists (hx : Has U (cp p 0)) :
    ∃ j : N M, Keep M U d j ∧ val M d (cp j 0) = val M d (cp p 0) := by
  let P := fun j => Has U (cp j 0) ∧ val M d (cp j 0) = val M d (cp p 0)
  have sp := collect_spec (M:=M) (P:=P) (by unfold P Has; fd)
  obtain ⟨j,hj,k⟩ := minimum ((sp p).mpr ⟨hx,rfl⟩)
  have a := (sp j).mp hj
  exact ⟨j,⟨a.1,fun i u v => k i ((sp i).mpr ⟨u,v.trans a.2⟩)⟩,a.2⟩

theorem extract : ∃ w : Plan M, Weights A B w := by
  obtain ⟨r,hr⟩ := code (M:=M) (f:=fun p => lo (val M d (cp p 0))) (by fd)
  let w : Plan M := ⟨collect M (Keep M U d),r,collect M (Wide A d)⟩
  have used (p) : Has w.used p ↔ Keep M U d p :=
    collect_spec (P:=Keep M U d) (by unfold Keep Has; fd) _
  have wide (p) : Has w.full p ↔ Wide A d p :=
    collect_spec (P:=Wide A d) (by unfold Wide ListCode.Pos ListCode.len Has; fd) _
  have route (p) : w.dest p = lo (val M d (cp p 0)) := congrFun hr p
  have orig {x : N M} (hx : Has U x) : Has U (cp (lo x) 0) ∧
      lo (val M d (cp (lo x) 0)) = lo (val M d x) :=
    t.across hx (A.start (t.sub _ hx).2.1) (lo_cp _ _).symm
  have active {q x : N M} (h : Has (w.tokens A q) x) : Has U x := by
    obtain ⟨hx,hp,_⟩ := (w.tokens_iff _ _ _).mp h
    exact (t.across ((used _).mp hp).1 hx (lo_cp _ _)).1
  have fixed {x : N M} (hx : A.Pos x) (hz : hi x = 0) : cp (lo x) 0 = x :=
    (congrArg (cp (lo x)) hz.symm).trans hx.1
  refine ⟨w,?_,?_⟩
  · intro p hp
    have h := ((used p).mp hp).1
    rw [route]
    have l := t.legal _ h
    rw [lo_cp] at l
    exact ⟨((A.pos_pair p 0).mp (t.sub _ h)).1,(t.maps _ h).2.1,l⟩
  intro q hq
  apply countOfBijection _ _ q d
  · intro x hx
    have e := ((w.tokens_iff _ _ _).mp hx).2.2.1
    rw [route,(orig (active hx)).2] at e
    have v := t.maps x (active hx)
    exact ⟨e,e ▸ v.2.2,v.1⟩
  · intro x y hx hy e
    have ax := active hx
    have ay := active hy
    obtain ⟨px,kx,_,rx⟩ := (w.tokens_iff _ _ _).mp hx
    obtain ⟨py,ky,_,ry⟩ := (w.tokens_iff _ _ _).mp hy
    rcases rx with r|r
    · exact t.exclusive ax ay ((wide _).mp r) e
    rcases ry with s|s
    · exact (t.exclusive ay ax ((wide _).mp s) e.symm).symm
    have a := (used _).mp kx
    have b := (used _).mp ky
    have u : val M d (cp (lo x) 0) = val M d (cp (lo y) 0) := by
      rw [fixed px r,fixed py s,e]
    have l := anti (a.2 _ b.1 u.symm) (b.2 _ a.1 u)
    exact (fixed px r).symm.trans ((congrArg (fun p => cp p 0) l).trans (fixed py s))
  · intro i hi
    obtain ⟨x,hx,v⟩ := t.onto _ ((B.pos_pair q i).mpr ⟨hq,hi⟩)
    have ax := t.sub _ hx
    have a := orig hx
    have l : w.dest (lo x) = q := by rw [route,a.2,v,lo_cp]
    by_cases h : Wide A d (lo x)
    · have keep : Keep M U d (lo x) := by
        refine ⟨a.1,fun j hj e => ?_⟩
        have k : Wide A d (lo (cp (lo x) 0)) := by rwa [lo_cp]
        exact .inl (cp_inj (t.exclusive a.1 hj k e.symm)).1
      exact ⟨x,(w.tokens_iff _ _ _).mpr ⟨ax,(used _).mpr keep,l,.inl ((wide _).mpr h)⟩,v⟩
    have eq : val M d x = val M d (cp (lo x) 0) :=
      Classical.byContradiction fun ne => h ⟨x,ax,rfl,ne⟩
    obtain ⟨j,u,rj⟩ := keep_exists a.1
    have e := rj.trans (eq.symm.trans v)
    refine ⟨cp j 0,(w.tokens_iff _ _ _).mpr ⟨t.sub _ u.1,?_⟩,e⟩
    rw [lo_cp,hi_cp,route,e,lo_cp]
    exact ⟨(used j).mpr u,rfl,.inr rfl⟩

end Match
end IU225
