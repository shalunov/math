import IU881Card
/-! Work with equal-length prefixes of the two actual tapes. -/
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


theorem twice_mono (h : m ≤ n) : ev m ≤ ev n :=
  ll (monoL _ h) (monoR _ h)

theorem ev_add (k m : N M) : ev (plus k m) = plus (ev k) (ev m) := by
  apply D.ind (r:=fun i => ev (plus k i) = plus (ev k) (ev i)) _ _ _ m
  · unfold ev; fd
  · simp only [p0,ev0]
  · intro i h; rw [ps,evS,h,evS,ps,ps]

theorem parity_lt (h : m < ev n) :
    ∃ i, i < n ∧ (m = ev i ∨ m = S (ev i)) := by
  obtain ⟨i,e⟩ := parity m
  refine ⟨i,?_,e⟩
  apply (split_lt _ _).resolve_right
  intro u
  rcases e with rfl|rfl
  · exact nlt (twice_mono u) h
  · exact nlt (ll (twice_mono u) (le_of_lt (next _))) h

theorem is_bit (x : Real M) (i : N M) : M.mem i.v x.v ↔ bit x i = 1 := by
  unfold bit
  by_cases h : M.mem i.v x.v <;> simp [h,Ne.symm nz]

def weave (n : N M) (X Y : M.obj) :=
  cut M (ev n).v fun t =>
    ∃ i : N M, (t = (ev i).v ∧ M.mem i.v X) ∨ (t = (S (ev i)).v ∧ M.mem i.v Y)

theorem weaveV (a : Num A i) (b : V A f) (c : V A g) :
    V A (fun z => weave (i z) (f z) (g z)) := by
  unfold weave ev; sets881

theorem weave_mem (n : N M) (X Y t : M.obj) :
    M.mem t (weave n X Y) ↔ M.mem t (ev n).v ∧
      ∃ i : N M, (t = (ev i).v ∧ M.mem i.v X) ∨ (t = (S (ev i)).v ∧ M.mem i.v Y) :=
  mem_cut _ (by unfold ev; sets881) _

theorem weave_sub (n : N M) (X Y : M.obj) : M.sub (weave n X Y) (ev n).v :=
  fun _ h => ((weave_mem _ _ _ _).mp h).1

theorem weave_even (h : m < n) (X Y : M.obj) :
    M.mem (ev m).v (weave n X Y) ↔ M.mem m.v X := by
  rw [weave_mem,and_iff_right (show M.mem (ev m).v (ev n).v from trans (next _) (evlt h))]
  constructor
  · rintro ⟨j,⟨a,b⟩|⟨a,b⟩⟩
    · rwa [ev_inj (N.ext a)]
    · exact (ev_ne_odd _ _ (N.ext a)).elim
  · exact fun v => ⟨m,.inl ⟨rfl,v⟩⟩

theorem weave_odd (h : m < n) (X Y : M.obj) :
    M.mem (S (ev m)).v (weave n X Y) ↔ M.mem m.v Y := by
  rw [weave_mem,and_iff_right (show M.mem (S (ev m)).v (ev n).v from evlt h)]
  constructor
  · rintro ⟨j,⟨a,b⟩|⟨a,b⟩⟩
    · exact (ev_ne_odd _ _ (N.ext a.symm)).elim
    · rwa [odd_inj (N.ext a)]
  · exact fun v => ⟨m,.inr ⟨rfl,v⟩⟩

theorem weave_inj (x : M.sub X n.v) (y : M.sub Y n.v)
    (u' : M.sub u n.v) (v' : M.sub v n.v) (e : weave n X Y = weave n u v) :
    X = u ∧ Y = v := by
  constructor
  · apply word_eq _ x u'; intro i hi
    rw [← weave_even hi X Y,e,weave_even hi]
  · apply word_eq _ y v'; intro i hi
    rw [← weave_odd hi X Y,e,weave_odd hi]

theorem weave_agree (h : m ≤ n) (s : same m X u) (t : same m Y v) :
    same (ev m) (weave m X Y) (weave n u v) := by
  intro i hi
  obtain ⟨j,hj,rfl|rfl⟩ := parity_lt hi
  · rw [weave_even hj,weave_even (tll hj h),s _ hj]
  · rw [weave_odd hj,weave_odd (tll hj h),t _ hj]

theorem weave_join (n : N M) (x y : Real M) :
    same (ev n) (weave n x.v y.v) (join x y).v := by
  intro i hi
  obtain ⟨j,hj,rfl|rfl⟩ := parity_lt hi
  · rw [weave_even hj,is_bit,is_bit]; exact iff_of_eq (congrArg (· = (1 : N M)) (join_spec x y j).1.symm)
  · rw [weave_odd hj,is_bit,is_bit]; exact iff_of_eq (congrArg (· = (1 : N M)) (join_spec x y j).2.symm)

def half (n : N M) (w : M.obj) (q : Fn M) :=
  cut M n.v fun t => M.mem (q (asN M t)).v w

theorem halfV {q : Fn M} (a : Num A i) (v : V A f) (d : Inside q) :
    V A fun z => half (i z) (f z) q :=
  vcut a.v (((FnV.fixed d).call (Num.norm (V.last _))).v.mem v.up)

theorem half_mem (n : N M) (w : M.obj) {q : Fn M} (d : Inside q) (t) :
    M.mem t (half n w q) ↔ M.mem t n.v ∧ M.mem (q (asN M t)).v w :=
  mem_cut _ (((FnV.fixed d).call (Num.norm (V.root M))).v.mem (V.const _)) _

theorem half_sub (n : N M) (w : M.obj) {q : Fn M} (d : Inside q) :
    M.mem (half n w q) (words n) :=
  (in_words _ _).mpr (fun _ h => ((half_mem _ _ d _).mp h).1)

theorem half_inj (x : M.mem X (words (ev n))) (y : M.mem Y (words (ev n)))
    (a : half n X ev = half n Y ev)
    (b : half n X (fun i => S (ev i)) = half n Y (fun i => S (ev i))) : X = Y := by
  apply word_eq _ ((in_words _ _).mp x) ((in_words _ _).mp y)
  intro i hi
  have h (j) (hj : j < n) (q) (d : Inside q) (e : half n X q = half n Y q) :
      M.mem (q j).v X ↔ M.mem (q j).v Y := by
    have p : (M.mem j.v (half n X q) ↔ M.mem j.v (half n Y q)) := by rw [e]
    rwa [half_mem _ _ d,half_mem _ _ d,asN_v,and_iff_right (show M.mem j.v n.v from hj),
      and_iff_right (show M.mem j.v n.v from hj)] at p
  obtain ⟨j,hj,rfl|rfl⟩ := parity_lt hi
  · exact h j hj _ (ev_in M) a
  · exact h j hj _ (odd_in M) b

end IU881.Freeze
