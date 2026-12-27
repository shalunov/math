import IU222ZeroOne
open IU16410 IU222FO IU221FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Project
universe u
variable {M : Model.{u}} {I e i j : M.obj}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500

/-- A two-variable event in the model's own formula language. -/
def Event₂ (M : Model.{u}) (P : Real M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {x y : Γ → Real M},
    RV A x → RV A y → D A (fun t => P (x t) (y t))

variable {P : Real M → Real M → Prop}

theorem Event₂.rows (d : Event₂ M P) (i j : M.obj) :
    D (base M) (fun t => P (row M t i) (row M t j)) :=
  d (RV.view ((V.root _).rd (V.const _))) (RV.view ((V.root _).rd (V.const _)))

theorem project_tape (ad : AD M) (h : Numbered M I e) (hi : M.mem i I) (hj : M.mem j I)
    (d : Event₂ M P) :
    Typical M I (fun r => P (row M r i) (row M r j)) ↔
      Dyadic.Vanishes (fun z => ¬P (stripe z (serial M e i)) (stripe z (serial M e j))) := by
  have s := Dyadic.sample_null ad h (P:=fun t => ¬P (row M t i) (row M t j)) (Dyadic.sample_region I e (d.rows i j).neg)
  simp only [sample_at hi,sample_at hj] at s
  exact s

theorem pair_sections (ad : AD M) (c : CountableIn M (M.pair i j))
    (ne : i ≠ j) (d : Event₂ M P) :
    Typical M (M.pair i j) (fun r => P (row M r i) (row M r j)) ↔
      Typical M (single M i) (fun t =>
        Typical M (single M j) (fun u => P (row M t i) (row M u j))) := by
  have a : M.mem i (M.pair i j) := (M.pair_spec _ _ _).mpr (.inl rfl)
  have b : M.mem j (M.pair i j) := (M.pair_spec _ _ _).mpr (.inr rfl)
  have v : M.sub (single M i) (M.pair i j) := fun _ h => (single_mem.mp h).symm ▸ a
  have w : Complement M (M.pair i j) (single M i) (single M j) := by
    intro k
    rw [single_mem,single_mem,M.pair_spec]
    exact ⟨fun h => ⟨.inr h,h.symm ▸ ne.symm⟩,fun h => h.1.resolve_left h.2⟩
  rw [section_iff (sections_of_ad M ad) c v w (d.rows i j)]
  apply typical_congr
  intro r _
  apply typical_congr
  intro t _
  rw [splice_at a,splice_at b,single_mem,single_mem,ite_eq_left rfl,ite_eq_right ne.symm]

/-- Any two distinct sites of the original countable row family are independent.
All other coordinates can be discarded even for events on the completed law. -/
theorem two_independent_reals (ad : AD M) (c : CountableIn M I)
    (hi : M.mem i I) (hj : M.mem j I) (ne : i ≠ j) (d : Event₂ M P) :
    Typical M I (fun r => P (row M r i) (row M r j)) ↔
      Typical M (single M i) (fun t =>
        Typical M (single M j) (fun u => P (row M t i) (row M u j))) := by
  obtain ⟨e,h⟩ := c
  have sub : M.sub (M.pair i j) I := by
    intro k hk
    rcases (M.pair_spec _ _ _).mp hk with rfl|rfl
    · exact hi
    exact hj
  have h' := Dyadic.sub_numbered h sub
  have a : M.mem i (M.pair i j) := (M.pair_spec _ _ _).mpr (.inl rfl)
  have b : M.mem j (M.pair i j) := (M.pair_spec _ _ _).mpr (.inr rfl)
  exact (project_tape ad h hi hj d).trans
    ((project_tape ad h' a b d).symm.trans (pair_sections ad ⟨e,h'⟩ ne d))

theorem independent_stripes (ad : AD M) {m n : N M} (ne : m ≠ n) (d : Event₂ M P) :
    Dyadic.Vanishes (fun z => ¬P (stripe z m) (stripe z n)) ↔
      Typical M (single M m.v) (fun t =>
        Typical M (single M n.v) (fun u => P (row M t m.v) (row M u n.v))) := by
  let e := array M M.omega (fun x => x)
  have r (k : M.obj) (hk : M.mem k M.omega) : read M e k = k :=
    array_read (array_spec (V.root _)) hk
  have h : Numbered M M.omega e := ⟨fun k hk => by rwa [r _ hk],
    fun k l hk hl q => by rwa [r _ hk,r _ hl] at q⟩
  have u (k : N M) : serial M e k.v = k := N.ext ((serial_read h k.ok).trans (r _ k.ok))
  have t := project_tape ad h m.ok n.ok d
  rw [u,u] at t
  exact t.symm.trans (two_independent_reals ad ⟨e,h⟩ m.ok n.ok (fun eq => ne (N.ext eq)) d)

theorem positive_sections (ad : AD M) (c : CountableIn M I)
    (hi : M.mem i I) (hj : M.mem j I) (ne : i ≠ j) (d : Event₂ M P) :
    Positive M I (fun r => P (row M r i) (row M r j)) ↔
      Positive M (single M i) (fun t =>
        Positive M (single M j) (fun u => P (row M t i) (row M u j))) := by
  have h := two_independent_reals ad c hi hj ne
    (P:=fun x y => ¬ P x y) (fun a b => (d a b).neg)
  simp only [Positive,Typical,not_not] at h ⊢
  exact not_congr h

end IU223FO.Project
