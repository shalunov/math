import G53Active
import G53Paths

/-! Adaptive cuts are tested on generator occurrences, including loops. -/
noncomputable section
namespace G53
open Set Weiss
universe u
variable {X : Type u} [MulAction Γ X]

def Transport (A : X → Set Sing) (g : Γ) (x : X) :=
  ∀ p : Sing, shift g p ∈ A (g • x) ↔ p ∈ A x

theorem transport_iff (A : X → Set Sing) (g : Γ) (x : X) :
    Transport A g x ↔ A (g • x) = shift g '' A x := by
  constructor
  · intro h
    ext p
    constructor
    · intro e
      exact ⟨shift g⁻¹ p,(h _).mp (by simpa using e),shift_forth g p⟩
    · rintro ⟨y,hy,rfl⟩
      exact (h y).mpr hy
  · intro h p
    rw [h]
    exact (perm g).injective.mem_set_image

/-- m = 0 uses the root. Discarding this extra stage is harmless. -/
def permit (A : X → Set Sing) (m : ℕ) (s : Γ) (x : X) :=
  Gen s ∧ Transport A s x ∧ (s = a ∨ pole ∈ A x ∨ ¬active x (pref pole.val m))

theorem permit_symm {A : X → Set Sing} {m : ℕ} {s : Γ} {x : X}
    (t : permit A m s x) : permit A m s⁻¹ (s • x) := by
  have inv : s⁻¹ = s := inv_eq_of_mul_eq_one_right (gen_sq t.1)
  refine ⟨by rw [inv]; exact t.1,?_,?_⟩
  · intro p
    rw [inv_smul_smul]
    simpa only [shift_forth] using (t.2.1 (shift s⁻¹ p)).symm
  · rw [inv]
    rcases t.1 with e|h
    · exact .inl e
    have fp : run s (pref pole.val m) = pref pole.val m := by
      rw [← shift_pref,shift_pole h]
    rcases t.2.2 with e|e|e
    · exact .inl e
    · exact .inr (.inl (by simpa only [shift_pole h] using (t.2.1 pole).mpr e))
    · exact .inr (.inr (fun q => e ((active_move s x _).mp (by rwa [fp]))))

theorem path_transport {A : X → Set Sing} {m : ℕ} {x : X} {g : Γ}
    (p : Path (permit A m) x g) : Transport A g x := by
  induction p with
  | nil => intro p; rw [shift_one,one_smul]
  | @add g s _ e ih =>
    intro p
    rw [shift_mul,mul_smul,e.2.1,ih]

/-- Only rays retained in the original finite selection can contribute
at an active vertex, for every lifted word. -/
theorem path_support {A : X → Set Sing} {m : ℕ} {x : X} {g s : Γ}
    (p : Path (permit A m) x g) (t : permit A m s (g • x)) (ne : s ≠ a)
    {v : Node} (len : v.length = m) (act : active x v)
    (e : pref (shift g⁻¹ pole).val v.length = v) : shift g⁻¹ pole ∈ A x := by
  have h : run g v = pref pole.val m := by
    rw [len,shift_pref] at e
    exact (congrArg (run g) e).symm.trans (run_forth ..)
  rcases t.2.2 with f|f|f
  · exact (ne f).elim
  · exact (path_transport p _).mp (by rwa [shift_forth])
  · exact (f (by rw [← h]; exact (active_move g x v).mpr act)).elim

variable [MeasurableSpace X]

def BorelFamily (A : X → Set Sing) := MeasurableSet {z : X × Sing | z.2 ∈ A z.1}

omit [MulAction Γ X] in
theorem family_iff (A : X → Set Sing) :
    BorelFamily A ↔ ∀ p, MeasurableSet {x | p ∈ A x} := by
  constructor
  · intro h p
    exact (measurable_id.prodMk (measurable_const (a:=p))) h
  · intro h
    have e : {z : X × Sing | z.2 ∈ A z.1} = ⋃ p : Sing, {x | p ∈ A x} ×ˢ {p} := by
      ext z
      constructor
      · intro t
        exact mem_iUnion.mpr ⟨z.2,t,rfl⟩
      · intro t
        obtain ⟨p,h,e⟩ := mem_iUnion.mp t
        change z.2 ∈ A z.1
        rw [show z.2 = p from e]
        exact h
    unfold BorelFamily
    rw [e]
    exact MeasurableSet.iUnion fun p => (h p).prod (measurableSet_singleton p)

/-- A finite-ray selection. Thresholds may depend on x and s. -/
structure SelectionOn (U : Set X) (A : ℕ → X → Set Sing) : Prop where
  finite : ∀ n x, (A n x).Finite
  borel : ∀ n, BorelFamily (A n)
  covariance : ∀ s, Gen s → ∀ x ∈ U, ∃ m, ∀ n ≥ m, A n (s • x) = shift s '' A n x
  coverage : ∀ x ∈ U, pole ∈ P x → ∃ m, ∀ n ≥ m, pole ∈ A n x

theorem permit_eventual {A : ℕ → X → Set Sing} {U : Set X} (sel : SelectionOn U A)
    (s : Γ) (hs : Gen s) (x : X) (hx : x ∈ U) :
    ∃ m, ∀ n ≥ m, permit (A n) n s x := by
  obtain ⟨k,t⟩ := sel.covariance s hs x hx
  have u : ∃ j, ∀ n ≥ j, pole ∈ A n x ∨ ¬active x (pref pole.val n) := by
    by_cases e : pole ∈ P x
    · obtain ⟨j,c⟩ := sel.coverage x hx e
      exact ⟨j,fun n h => .inl (c n h)⟩
    · obtain ⟨j,c⟩ := not_forall.mp (show ¬∀ n, active x (pref pole.val n) from e)
      exact ⟨j,fun _ h => .inr (fun f => c (active_down x (pref_prefix pole.val h) f))⟩
  obtain ⟨j,h⟩ := u
  exact ⟨max k j,fun n hn => ⟨hs,(transport_iff ..).mpr (t n ((le_max_left k j).trans hn)),
    .inr (h n ((le_max_right k j).trans hn))⟩⟩

theorem permit_borel [StandardBorelSpace X] (act : BorelAction Γ X)
    {A : X → Set Sing} (mb : BorelFamily A) (m : ℕ) (s : Γ) :
    Borel (permit A m s) := by
  have b (p : Sing) : Borel (fun x => p ∈ A x) := (family_iff A).mp mb p
  exact (borel_const _).and ((borel_all fun p =>
    ((b (shift s p)).comp (act s)).iff (b p)).and
      ((borel_const _).or ((b pole).or (active_borel act _).not)))

end G53
