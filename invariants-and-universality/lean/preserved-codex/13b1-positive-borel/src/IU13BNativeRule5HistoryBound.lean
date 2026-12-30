import IU13B1RegularSmall

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock
variable {V : ZFCModel.{0}}

private theorem history_bound_pair {δ a b : V.obj} (ha : Inaccessible V δ)
    (ad : V.mem a δ) (bd : V.mem b δ) :
    ∃ t, V.mem t δ ∧ V.mem a t ∧ V.mem b t := by
  have inf : V.InfiniteCard δ := ⟨ha.1, .inr ha.2.1⟩
  rcases ha.1.1.2.2 _ _ ad bd with e | lt | lt
  · obtain ⟨t, td, bt⟩ := larger inf bd
    exact ⟨t, td, e.symm ▸ bt, bt⟩
  · obtain ⟨t, td, bt⟩ := larger inf bd
    exact ⟨t, td, ha.1.1.2.1 _ td _ bt _ lt, bt⟩
  · obtain ⟨t, td, at'⟩ := larger inf ad
    exact ⟨t, td, at', ha.1.1.2.1 _ td _ at' _ lt⟩

/-- A single internal bound for the actual earlier subtype domains,
the previous II token when present, the initial rank and an arbitrary
additional threshold. At the empty history no previous token is read.
The internally finite length is allowed to be nonstandard. -/
theorem native_rule5_history_bound
    {δ Hist Length Prev Subtypes Dom Types hist rankX ζ : V.obj}
    (ha : Inaccessible V δ)
    (lengths : V.Map Length Hist V.omega) (hh : V.mem hist Hist)
    (dm : V.Map Dom Types δ)
    (sm : V.Map (V.app Subtypes hist) (V.app Length hist) Types)
    (prev : V.app Length hist ≠ V.empty → V.mem (V.app Prev hist) Types)
    (xd : V.mem rankX δ) (zd : V.mem ζ δ) :
    ∃ t, V.mem t δ ∧ V.mem ζ t ∧ V.mem rankX t ∧
      (V.app Length hist ≠ V.empty →
        ∃ d, V.atPair Dom (V.app Prev hist) d ∧ V.mem d t) ∧
      ∀ l, V.mem l (V.app Length hist) →
        ∃ d, V.atPair Dom (V.app (V.app Subtypes hist) l) d ∧ V.mem d t := by
  obtain ⟨G, rel⟩ := V.relate (V.app Length hist) δ
    (push (V.app Subtypes hist) (V.env Dom))
    (fun s => ∃ v, V.atPair (s 2) (s 0) v ∧ V.atPair (s 3) v (s 1)) (by int16410)
  change V.Rel (V.app Length hist) δ G (fun l d =>
    ∃ v, V.atPair (V.app Subtypes hist) l v ∧ V.atPair Dom v d) at rel
  obtain ⟨gm, read⟩ := rel.map (by
    intro l ln
    have u := sm.2 _ ln
    have d := dm.2 _ u.1
    refine ⟨_, d.1, ⟨_, u.2, d.2⟩, ?_⟩
    rintro d' _ ⟨v, lv, vd⟩
    rw [← map_at sm lv] at vd
    exact (map_at dm vd).symm)
  have nd := ha.1.1.1 _ ha.2.1 _ (lengths.2 _ hh).1
  obtain ⟨b, bd, bound⟩ := small_bound ha ⟨_, nd, V.refl_bound _⟩ gm
  obtain ⟨a, ad, za, xa⟩ := history_bound_pair ha zd xd
  obtain ⟨c, cd, ac, bc⟩ := history_bound_pair ha ad bd
  have step : ∃ t, V.mem t δ ∧ V.mem c t ∧
      (V.app Length hist ≠ V.empty →
        ∃ d, V.atPair Dom (V.app Prev hist) d ∧ V.mem d t) := by
    by_cases eq : V.app Length hist = V.empty
    · obtain ⟨t, td, ct, _⟩ := history_bound_pair ha cd cd
      exact ⟨t, td, ct, fun ne => (ne eq).elim⟩
    · have d := dm.2 _ (prev eq)
      obtain ⟨t, td, ct, dt⟩ := history_bound_pair ha cd d.1
      exact ⟨t, td, ct, fun _ => ⟨_, d.2, dt⟩⟩
  obtain ⟨t, td, ct, previous⟩ := step
  have tr := ha.1.1.2.1 _ td
  have at' := tr _ ct _ ac
  refine ⟨t, td, tr _ at' _ za, tr _ at' _ xa, previous, ?_⟩
  intro l ln
  obtain ⟨v, lv, vd⟩ := read _ ln
  rw [← map_at sm lv] at vd
  exact ⟨_, vd, tr _ (tr _ ct _ bc) _ (bound _ ln)⟩

/-- Select the threshold before choosing a new domain τ. Every τ
strictly above it satisfies both the original domain-growth test
and the strict domain comparison at each eligible earlier row. -/
theorem native_rule5_above_history_bound
    {δ Hist Length Prev Subtypes Dom Types hist rankX ζ : V.obj}
    (ha : Inaccessible V δ)
    (lengths : V.Map Length Hist V.omega) (hh : V.mem hist Hist)
    (dm : V.Map Dom Types δ)
    (sm : V.Map (V.app Subtypes hist) (V.app Length hist) Types)
    (prev : V.app Length hist ≠ V.empty → V.mem (V.app Prev hist) Types)
    (xd : V.mem rankX δ) (zd : V.mem ζ δ) :
    ∃ t, V.mem t δ ∧ V.mem ζ t ∧ ∀ τ, V.mem τ δ → V.mem t τ →
      ((V.app Length hist = V.empty ∧ V.mem rankX τ) ∨
        (V.app Length hist ≠ V.empty ∧
          ∃ d, V.atPair Dom (V.app Prev hist) d ∧ V.mem d τ)) ∧
      ∀ l, V.mem l (V.app Length hist) →
        ∃ d, V.atPair Dom (V.app (V.app Subtypes hist) l) d ∧ V.mem d τ := by
  obtain ⟨t, td, zt, xt, previous, prior⟩ :=
    native_rule5_history_bound ha lengths hh dm sm prev xd zd
  refine ⟨t, td, zt, ?_⟩
  intro τ τd tt
  have lift := ha.1.1.2.1 _ τd _ tt
  constructor
  · by_cases eq : V.app Length hist = V.empty
    · exact .inl ⟨eq, lift _ xt⟩
    · obtain ⟨d, pd, dt⟩ := previous eq
      exact .inr ⟨eq, d, pd, lift _ dt⟩
  · intro l ln
    obtain ⟨d, ld, dt⟩ := prior _ ln
    exact ⟨d, ld, lift _ dt⟩

end IU13B1.RankClock
