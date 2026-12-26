import IU311Support
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

def sw (M : Model.{u}) (r z x : M.obj) := if x = r then z else if x = z then r else x
def renamed (M : Model.{u}) (r z a : M.obj) :=
  cut M (Cantor M) fun x => M.mem (sw M r z x) a
def movedTuple (M : Model.{u}) (r z n t : M.obj) :=
  tab M n (fun i => renamed M r z (read M t i))

theorem vsw {Γ : Type u} {A : Ctx M Γ} {a : Γ → M.obj} (r z : M.obj)
    (ha : V A a) : V A (fun t => sw M r z (a t)) := by
  unfold sw
  repeat' first | with_reducible apply V.ite | step311

variable {r z n t a : M.obj}

theorem sw_twice (r z x : M.obj) : sw M r z (sw M r z x) = x := by
  by_cases e : x = r
  · subst x
    by_cases k : z = r
    · subst z
      simp [sw]
    · simp [sw,k]
  by_cases k : x = z
  · subst x
    simp [sw,e]
  simp [sw,e,k]

theorem sw_real (hr : M.mem r (Cantor M)) (hz : M.mem z (Cantor M))
    {x : M.obj} (hx : M.mem x (Cantor M)) : M.mem (sw M r z x) (Cantor M) := by
  unfold sw
  split
  · exact hz
  split <;> assumption

theorem renamed_iff (r z a x : M.obj) :
    M.mem x (renamed M r z a) ↔ M.mem x (Cantor M) ∧ M.mem (sw M r z x) a :=
  mem_cut _ (by repeat' first | with_reducible apply vsw | step311) _

theorem renamed_win (hr : M.mem r (Cantor M)) (hz : M.mem z (Cantor M))
    (ha : Win M a) : Win M (renamed M r z a) := by
  refine ⟨ha.1.image (f:=sw M r z) (vsw r z (V.root _)) ?_,
    fun _ h => ((renamed_iff _ _ _ _).mp h).1⟩
  intro y
  rw [renamed_iff]
  exact ⟨fun h => ⟨_,h.2,sw_twice _ _ _⟩,by
    rintro ⟨x,hx,rfl⟩
    exact ⟨sw_real hr hz (ha.2 _ hx),by rwa [sw_twice]⟩⟩

theorem renamed_Xh (hr : M.mem r (Cantor M)) (hz : M.mem z (Cantor M))
    (ha : Xh M a) : Xh M (renamed M r z a) := by
  obtain ⟨p,hp,h⟩ := ha
  obtain ⟨q,hq,he⟩ := map_exists M.omega (f:=fun i => sw M r z (read M p i))
    (vsw r z (by obj311))
  refine ⟨q,⟨hq,fun i hi => ?_⟩,fun x => ?_⟩
  · rw [he _ hi,letter_iff]
    rcases (letter_iff _ _).mp (hp.2 i hi) with e|e
    · exact .inl (sw_real hr hz e)
    · exact .inr (by rw [e]; simp [sw,Ne.symm (real_not_blank hr),Ne.symm (real_not_blank hz)])
  rw [renamed_iff,h]
  apply and_congr_right
  intro hx
  constructor
  · rintro ⟨_,i,hi⟩
    exact ⟨i,by rw [he _ i.ok,hi,sw_twice]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨sw_real hr hz hx,i,by rw [he _ i.ok,sw_twice]⟩

theorem moved_spec (r z n t : M.obj) :
    On M n (movedTuple M r z n t) ∧ ∀ i, M.mem i n →
      read M (movedTuple M r z n t) i = renamed M r z (read M t i) :=
  tab_spec _ (by unfold renamed; repeat' first | with_reducible apply vsw | step311)

theorem moved_shape (hr : M.mem r (Cantor M)) (hz : M.mem z (Cantor M)) :
    EqualShape M n t (movedTuple M r z n t) := by
  intro c
  constructor
  · rintro (h|⟨D,hD,hs,hm⟩)
    · exact .inl h
    have hd := renamed_win hr hz ⟨hD,hs⟩
    refine .inr ⟨_,hd.1,hd.2,fun i => (hm i).trans (and_congr_right fun hi => ?_)⟩
    rw [(moved_spec _ _ _ _).2 _ hi]
    constructor
    · intro h y hy
      have e := (renamed_iff _ _ _ _).mp hy
      exact (renamed_iff _ _ _ _).mpr ⟨e.1,h _ e.2⟩
    · intro h y hy
      have e := h _ ((renamed_iff r z D (sw M r z y)).mpr
        ⟨sw_real hr hz (hs _ hy),by rwa [sw_twice]⟩)
      have a := ((renamed_iff _ _ _ _).mp e).2
      rwa [sw_twice] at a
  · rintro (h|⟨D,hD,hs,hm⟩)
    · exact .inl h
    have hd := renamed_win hr hz ⟨hD,hs⟩
    refine .inr ⟨_,hd.1,hd.2,fun i => (hm i).trans (and_congr_right fun hi => ?_)⟩
    rw [(moved_spec _ _ _ _).2 _ hi]
    constructor
    · intro h y hy
      have e := ((renamed_iff _ _ _ _).mp
        (h _ ((renamed_iff _ _ _ _).mp hy).2)).2
      rwa [sw_twice] at e
    · intro h y hy
      exact (renamed_iff _ _ _ _).mpr ⟨hs _ hy,h _
        ((renamed_iff _ _ _ _).mpr ⟨sw_real hr hz (hs _ hy),by rwa [sw_twice]⟩)⟩


theorem remove_unmarked (ht : Vector M n t) (it : Injects M n t) (hn : M.mem n M.omega)
    (hr : M.mem r (Cantor M)) (h : ¬ M.mem r a) (ha : ∀ x, M.mem x a → Seen M n t x) :
    ∃ v, Vector M n v ∧ Injects M n v ∧ EqualShape M n t v ∧ ¬ Seen M n v r ∧
      ∀ x, M.mem x a → ∀ i, M.mem i n → (M.mem x (read M t i) ↔ M.mem x (read M v i)) := by
  obtain ⟨z,hz,notin⟩ := fresh_real ht hn
  obtain ⟨on,e⟩ := moved_spec r z n t
  refine ⟨_,⟨on,fun i hi => by rw [e _ hi]; exact renamed_Xh hr hz (ht.2 _ hi)⟩,?_,
    moved_shape hr hz,?_,?_⟩
  · intro i j hi hj eq
    rw [e _ hi,e _ hj] at eq
    apply it _ _ hi hj
    apply M.ext
    intro x
    by_cases hx : M.mem x (Cantor M)
    · have ext (s : M.obj) :
          M.mem (sw M r z x) (renamed M r z s) ↔ M.mem x s := by
        rw [renamed_iff,sw_twice,and_iff_right (sw_real hr hz hx)]
      rw [← ext (read M t i),← ext (read M t j),eq]
    exact ⟨fun k => (hx ((ht.2 i hi).sub _ k)).elim,fun k => (hx ((ht.2 j hj).sub _ k)).elim⟩
  · rintro ⟨i,hi,hm⟩
    rw [e _ hi,renamed_iff,sw,ite_eq_left rfl] at hm
    exact notin ⟨_,hi,hm.2⟩
  · intro x hx i hi
    obtain ⟨j,hj,hy⟩ := ha _ hx
    have ne : x ≠ r := fun eq => h (eq ▸ hx)
    have nz : x ≠ z := fun eq => notin ⟨j,hj,eq ▸ hy⟩
    rw [e _ hi,renamed_iff,and_iff_right ((ht.2 j hj).sub _ hy),sw,ite_eq_right ne,ite_eq_right nz]

end IU311Internal
