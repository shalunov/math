import IU881Selector
/-! From uniform section bounds at all even levels to a single joint
budget. We spend one extra bit to round odd levels up. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}


def appendBits (n m : N M) (X Y : M.obj) :=
  cut M (plus n m).v fun t => M.mem t X ∨ ∃ i : N M, t = (plus n i).v ∧ M.mem i.v Y

theorem appendV (n m : N M) (x : V A f) (y : V A g) :
    V A fun z => appendBits n m (f z) (g z) := by unfold appendBits; sets881

theorem app_mem (n m : N M) (X Y t : M.obj) :
    M.mem t (appendBits n m X Y) ↔ M.mem t (plus n m).v ∧
      (M.mem t X ∨ ∃ i : N M, t = (plus n i).v ∧ M.mem i.v Y) :=
  mem_cut _ (by sets881) _

theorem app_front (h : k < n) (m : N M) (X Y : M.obj) :
    M.mem k.v (appendBits n m X Y) ↔ M.mem k.v X := by
  rw [app_mem,and_iff_right (show M.mem k.v (plus n m).v from tll h (leP _ _))]
  apply or_iff_left
  rintro ⟨i,e,_⟩
  exact nlt (leP n i) ((N.ext e) ▸ h)

theorem app_back (h : k < m) (s : M.sub X n.v) (Y : M.obj) :
    M.mem (plus n k).v (appendBits n m X Y) ↔ M.mem k.v Y := by
  rw [app_mem,and_iff_right (show M.mem (plus n k).v (plus n m).v from strictR n h),
    or_iff_right (fun a => nlt (leP _ _) (s _ a))]
  constructor
  · rintro ⟨i,e,u⟩; rwa [cancel (N.ext e)]
  · exact fun v => ⟨k,rfl,v⟩

theorem app_inj (s : M.sub X n.v) (t : M.sub Y m.v)
    (a : M.sub u n.v) (b : M.sub v m.v)
    (e : appendBits n m X Y = appendBits n m u v) : X = u ∧ Y = v := by
  constructor
  · apply word_eq _ s a; intro i h
    rw [← app_front h m X Y,e,app_front h]
  · apply word_eq _ t b; intro i h
    rw [← app_back h s Y,e,app_back h a]

theorem unweave (h : M.mem w (words (ev n))) :
    weave n (half n w ev) (half n w (fun i => S (ev i))) = w := by
  apply word_eq _ (weave_sub _ _ _) ((in_words _ _).mp h)
  intro i hi
  obtain ⟨j,hj,rfl|rfl⟩ := parity_lt hi
  · rw [weave_even hj,half_mem _ _ (ev_in M),asN_v,and_iff_right
      (show M.mem j.v n.v from hj)]
  · rw [weave_odd hj,half_mem _ _ (odd_in M),asN_v,and_iff_right
      (show M.mem j.v n.v from hj)]

theorem select_vertical (h : ∀ x, M.mem x (words n) → fits M (vertical O x n) (words m)) :
    ∃ G, ∀ x, M.mem x (words n) → inj M (vertical O x n) (words m) (read M G x) := by
  apply word_ind n (p:=fun U => ∃ G, ∀ x, M.mem x U →
    inj M (vertical O x n) (words m) (read M G x)) (words n) (fun _ a => a)
  · intro Γ A g v; repeat' first | with_reducible apply injD |
      with_reducible apply vertV | fs881
  · exact ⟨M.empty,fun _ u => (M.empty_spec _ u).elim⟩
  · rintro W w _ hw out ⟨G,e⟩
    obtain ⟨f,v⟩ := h _ hw
    obtain ⟨g,t,q⟩ := extend_graph M W w G f
    refine ⟨g,fun x hx => ?_⟩
    rcases tag_mem.mp hx with a|rfl
    · rw [q _ a (fun u => out (u ▸ a))]; exact e _ a
    · rwa [t]

theorem upper_grid (h : ∀ x, M.mem x (words n) → fits M (vertical O x n) (words m)) :
    fits M (level O (ev n)) (words (plus n m)) := by
  obtain ⟨G,g⟩ := select_vertical h
  let x := fun w => half n w ev
  let y := fun w => half n w (fun i => S (ev i))
  let z := fun w => read M (read M G (x w)) (y w)
  have X (w) : M.mem (x w) (words n) := half_sub n w (ev_in M)
  have Y (w) : M.mem (y w) (words n) := half_sub n w (odd_in M)
  have a (w) (hw : M.mem w (level O (ev n))) : M.mem (y w) (vertical O (x w) n) := by
    have e := (level_mem _ _ _).mp hw
    apply (vert_mem _ _ _ _).mpr
    exact ⟨(in_words _ _).mp (Y w),by unfold y x; rwa [unweave ((in_words _ _).mpr e.1)]⟩
  have b (w) (hw : M.mem w (level O (ev n))) : M.sub (z w) m.v :=
    (in_words _ _).mp ((g _ (X w)).1 _ (a w hw))
  have vx : V (base M) x := halfV (Num.const _) (V.root _) (ev_in M)
  have vy : V (base M) y := halfV (Num.const _) (V.root _) (odd_in M)
  have vz : V (base M) z := ((V.const _).rd vx).rd vy
  refine ⟨_,inj_graph _ _ (appendV n m vx vz) (fun _ _ =>
    (in_words _ _).mpr (fun _ e => ((app_mem _ _ _ _ _).mp e).1)) ?_⟩
  intro w t hw ht e
  obtain ⟨u,v⟩ := app_inj ((in_words _ _).mp (X w)) (b w hw)
    ((in_words _ _).mp (X t)) (b t ht) e
  have o := a w hw
  unfold z at v
  rw [u] at v o
  exact half_inj ((in_words _ _).mpr ((level_mem _ _ _).mp hw).1)
    ((in_words _ _).mpr ((level_mem _ _ _).mp ht).1) u ((g _ (X t)).2 _ _ o (a _ ht) v)

theorem sub_length (h : k ≤ n) : ∃ m, n = plus k m := by
  apply D.ind (r:=fun t => k ≤ t → ∃ m, t = plus k m) _ _ _ n h
  · fd
  · intro u; exact ⟨0,by rw [p0,anti u (zle _)]⟩
  · intro i ih e
    rcases e with e|e
    · exact ⟨0,by rw [p0,e]⟩
    obtain ⟨j,t⟩ := ih (ltS.mp e)
    exact ⟨S j,by rw [ps,t]⟩

theorem price (h : ∀ n, (∃ w, seen M O w (ev n)) →
    S k ≤ n ∧ ∀ m, n = plus (S k) m → ∀ x, M.mem x (words n) →
      fits M (vertical O x n) (words m)) : budget M O k := by
  intro m
  have r : ∃ n, plus k m ≤ ev n ∧ ev n ≤ S (plus k m) := by
    obtain ⟨i,e|e⟩ := parity (plus k m)
    · exact ⟨i,by rw [e]; exact refl _,by rw [e]; exact le_of_lt (next _)⟩
    · exact ⟨S i,by rw [e,evS]; exact le_of_lt (next _),by rw [e,evS]; exact refl _⟩
  obtain ⟨n,u,v⟩ := r
  by_cases e : ∃ w, seen M O w (ev n)
  · obtain ⟨a,b⟩ := h n e
    obtain ⟨l,j⟩ := sub_length a
    obtain ⟨f,ff⟩ := upper_grid (b _ j)
    have d : plus n l ≤ m := by
      have t : ev n = plus (S k) (plus n l) := by
        rw [comm n l,← IU821FO.add_assoc,← j]; rfl
      rw [t,sp] at v
      exact (total _ _).resolve_right (fun r => nlt v (ss.mpr (strictR _ r)))
    refine ⟨f,fun w hw z hz => ?_,fun _ _ x y => ff.2 _ _
      ((level_mem _ _ _).mpr (seen_le x u)) ((level_mem _ _ _).mpr (seen_le y u))⟩
    obtain ⟨i,rfl,q⟩ := Slots.nat_covered ((in_words _ _).mp
      (ff.1 _ ((level_mem _ _ _).mpr (seen_le hw u)))) hz
    exact tll q d
  exact ⟨M.empty,fun _ z => (e ⟨_,seen_le z u⟩).elim,fun _ _ z => (e ⟨_,seen_le z u⟩).elim⟩

end IU881.Freeze
