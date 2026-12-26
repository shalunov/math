import IU311PayloadStep
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000


variable {I ar L e n a b s t w F : M.obj}

theorem one_index (M : Model.{u}) {i : M.obj} (hi : M.mem i (1 : N M).v) : i = M.empty :=
  ((mem_succ 0 _).mp hi).resolve_left (M.empty_spec _)

theorem unary_spec (s : M.obj) :
    On M (1 : N M).v (unary M s) ∧ ∀ i, M.mem i (1 : N M).v → read M (unary M s) i = s :=
  tab_spec _ (V.const s)

theorem one_distinct (s : M.obj) : Injects M (1 : N M).v (unary M s) :=
  fun _ _ h k _ => (one_index _ h).trans (one_index _ k).symm

theorem one_vector (hs : Xh M s) : Vector M (1 : N M).v (unary M s) :=
  ⟨(unary_spec _).1,fun _ hi => by rw [(unary_spec _).2 _ hi]; exact hs⟩

theorem one_input (hs : X M s) : Input M (1 : N M).v (unary M s) :=
  ⟨(unary_spec _).1,one_distinct _,fun _ hi => by rw [(unary_spec _).2 _ hi]; exact hs⟩

theorem one_act (e s : M.obj) :
    act M e (1 : N M).v (unary M s) = unary M (read M e s) := by
  apply On.ext (act_spec _ _ _).1 (unary_spec _).1
  intro i hi
  rw [(act_spec _ _ _).2 i hi,(unary_spec _).2 i hi,(unary_spec _).2 i hi]

theorem one_shape (s t : M.obj) :
    EqualShape M (1 : N M).v (unary M s) (unary M t) := by
  have split (v c : M.obj) (h : Shape M (1 : N M).v v c) :
      c = M.empty ∨ c = (1 : N M).v := by
    rcases h with h|⟨d,_,_,hm⟩
    · exact .inl h
    by_cases ex : ∃ i, M.mem i c
    · obtain ⟨i,hi⟩ := ex
      exact .inr (M.ext _ _ fun j => ⟨fun hj => ((hm _).mp hj).1,fun hj =>
        ((one_index _ ((hm i).mp hi).1).trans (one_index _ hj).symm) ▸ hi⟩)
    exact .inl (M.ext _ _ fun j => ⟨fun hj => (ex ⟨_,hj⟩).elim,
      fun hj => (M.empty_spec _ hj).elim⟩)
  intro c
  constructor <;> intro h <;> rcases split _ _ h with rfl|rfl
  · exact .inl rfl
  · exact full_shape _ _
  · exact .inl rfl
  · exact full_shape _ _

theorem mask_pos (hc : Cell M I ar n a b) : ∃ i, M.mem i n ∧ M.mem i b := by
  apply Classical.byContradiction
  intro no
  exact hc.2.2 (M.ext _ _ fun i => ⟨fun h => (no ⟨i,hc.2.1 _ h,h⟩).elim,
    fun h => (M.empty_spec _ h).elim⟩)

theorem one_in {j : M.obj} (hj : read M ar j = (1 : N M).v) :
    InList M ar L e j (unary M s) w ↔
      M.mem w (read M (read M L j) (unary M (read M e s))) := by
  rw [InList,hj,one_act]

theorem emitted_occurs (hc : Cell M I ar n a b) (hs : Xh M s)
    (emit : Emits M L e n a b s w) : Occurs M I ar L e w := by
  obtain ⟨i,hi,yes⟩ := mask_pos hc
  obtain ⟨hj,eq⟩ := hc.1.2.2 i hi
  exact ⟨_,hj,unary M s,eq.symm ▸ one_vector hs,eq.symm ▸ one_distinct _,
    (one_in eq).mpr ((emit _ hi).mp yes)⟩

theorem emitted_bound (hc : Cell M I ar n a b) (hs : Xh M s)
    (emit : Emits M L e n a b s w) (sup : Support M I ar L e w F) : M.sub F s := by
  obtain ⟨i,hi,yes⟩ := mask_pos hc
  obtain ⟨hj,eq⟩ := hc.1.2.2 i hi
  intro r hr
  obtain ⟨j,jn,hj'⟩ := (sup _).mp hr _ hj (unary M s)
    (eq.symm ▸ one_vector hs) (eq.symm ▸ one_distinct _)
    ((one_in eq).mpr ((emit _ hi).mp yes))
  rw [eq] at jn
  rwa [(unary_spec _).2 _ jn] at hj'

theorem replay_cell (hc : Cell M I ar n a b) (hs : Xh M s) (ht : Xh M t)
    (emit : Emits M L e n a b s w) (sup : Support M I ar L e w F)
    (loc : Local M I ar L e w F) (sub : M.sub F t) : Emits M L e n a b t w := by
  have fs := emitted_bound hc hs emit sup
  intro i hi
  obtain ⟨hj,eq⟩ := hc.1.2.2 i hi
  have u := loc _ hj (unary M s) (unary M t)
  rw [one_in eq,one_in eq,eq] at u
  refine (emit i hi).trans (u (one_vector hs) (one_vector ht) (one_distinct _)
    (one_distinct _) (one_shape _ _) ?_)
  intro r hr j hn
  rw [(unary_spec _).2 _ hn,(unary_spec _).2 _ hn]
  exact ⟨fun _ => sub r hr,fun _ => fs r hr⟩

theorem emits_twice {g h : M.obj} (hs : Xh M s) :
    Emits M L (twice M g h) n a b s w ↔
      Emits M L (build M g) n a b (read M (build M h) s) w := by
  unfold Emits
  rw [(twice_spec _ _).2 _ hs]

end IU311Internal
