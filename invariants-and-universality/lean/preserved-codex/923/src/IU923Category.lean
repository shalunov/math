import IU923Base

/-! Category witnesses indexed by finite approximations to a Baire-space
witness. No regularity assumption on a projection is used in constructing
its open sets. -/

open Set TopologicalSpace

namespace IU923

variable {A : Type} [TopologicalSpace A]

/-- A nonempty open root and nested open children with dense union. -/
structure OpenScheme (U : List ℕ → Set A) : Prop where
  root : (U []).Nonempty
  isOpen : ∀ s, IsOpen (U s)
  nested : ∀ s i, U (s ++ [i]) ⊆ U s
  dense : ∀ s, U s ⊆ closure (⋃ i : ℕ, U (s ++ [i]))

/-- Section after restricting the witness coordinate to a cylinder. -/
def prefixProjection (R : Set (A × B)) (s : List ℕ) : Set A :=
  {x | ∃ w ∈ cyl s, (x, w) ∈ R}

namespace Category

def initial (w : B) (n : ℕ) := List.ofFn fun i : Fin n => w i

theorem initial_succ (w : B) (n : ℕ) :
    initial w (n+1) = initial w n ++ [w n] := by
  unfold initial
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

theorem mem_cyl_iff {w : B} {s : List ℕ} : w ∈ cyl s ↔ initial w s.length = s := by
  constructor
  · intro h
    exact (congrArg List.ofFn (funext h)).trans (List.ofFn_get s)
  · intro h i
    exact congrFun (List.ofFn_injective (h.trans (List.ofFn_get s).symm)) i

theorem mem_cyl_initial (w : B) (n : ℕ) : w ∈ cyl (initial w n) := by
  rw [mem_cyl_iff]
  simp [initial]

omit [TopologicalSpace A] in
theorem proj_nested (R : Set (A × B)) (s : List ℕ) (i : ℕ) :
    prefixProjection R (s ++ [i]) ⊆ prefixProjection R s := by
  rintro x ⟨w, hw, hx⟩
  refine ⟨w, mem_cyl_iff.mpr ?_, hx⟩
  rw [mem_cyl_iff, List.length_append, List.length_singleton, initial_succ] at hw
  exact List.append_inj_left hw (by simp [initial])

omit [TopologicalSpace A] in
theorem proj_child (R : Set (A × B)) (s : List ℕ) {x : A} (h : x ∈ prefixProjection R s) :
    ∃ i, x ∈ prefixProjection R (s ++ [i]) := by
  obtain ⟨w, hw, hx⟩ := h
  refine ⟨w s.length, w, mem_cyl_iff.mpr ?_, hx⟩
  rw [List.length_append, List.length_singleton, initial_succ, mem_cyl_iff.mp hw]

theorem boundary_meagre {S : Set A} (h : IsClosed S) : IsMeagre (frontier S) := by
  apply IsNowhereDense.isMeagre
  rw [IsNowhereDense, isClosed_frontier.closure_eq, interior_frontier h]

section Forward

variable [SecondCountableTopology A]

private def thin (S : Set A) : Set A :=
  ⋃ V ∈ {V ∈ countableBasis A | IsMeagre (V ∩ S)}, V

def core (S : Set A) := interior (thin S)ᶜ

private theorem thin_open (S : Set A) : IsOpen (thin S) :=
  isOpen_biUnion fun _ h => isOpen_of_mem_countableBasis h.1

private theorem core_mono {S T : Set A} (h : S ⊆ T) : core S ⊆ core T := by
  apply interior_mono
  apply compl_subset_compl.mpr
  intro x hx
  obtain ⟨V, ⟨hb, hm⟩, hxV⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨V, ⟨hb, hm.mono (inter_subset_inter_right _ h)⟩, hxV⟩

theorem core_local {S V : Set A} {x : A} (hx : x ∈ core S) (hv : IsOpen V)
    (hxv : x ∈ V) : ¬ IsMeagre (V ∩ S) := by
  intro hm
  obtain ⟨W, hb, hxW, hW⟩ := (isBasis_countableBasis A).exists_subset_of_mem_open hxv hv
  exact (show x ∉ thin S from interior_subset hx)
    (mem_iUnion₂.mpr ⟨W, ⟨hb, hm.mono (inter_subset_inter_left _ hW)⟩, hxW⟩)

theorem core_exception (S : Set A) : IsMeagre (S \ core S) := by
  have ht : IsMeagre (thin S ∩ S) := by
    rw [thin, iUnion₂_inter]
    exact isMeagre_biUnion ((countable_countableBasis A).mono (sep_subset _ _)) fun _ h => h.2
  refine (ht.union (boundary_meagre (thin_open S).isClosed_compl)).mono ?_
  rintro x ⟨hx, hn⟩
  by_cases h : x ∈ thin S
  · exact Or.inl ⟨h, hx⟩
  · exact Or.inr ⟨subset_closure h, hn⟩

theorem projection_scheme (R : Set (A × B)) (h : ¬ IsMeagre (Prod.fst '' R)) :
    ∃ U, OpenScheme U ∧ ∀ s, U s ⊆ closure (prefixProjection R s) := by
  let S := prefixProjection R
  refine ⟨fun s => core (S s), ⟨?_, fun _ => isOpen_interior,
    fun s i => core_mono (proj_nested R s i), ?_⟩, ?_⟩
  · by_contra hn
    apply h
    refine (core_exception (S [])).mono ?_
    rintro _ ⟨⟨x,w⟩, hx, rfl⟩
    exact ⟨⟨w, mem_cyl_iff.mpr rfl, hx⟩, fun hx' => hn ⟨x, hx'⟩⟩
  · intro s x hx
    refine mem_closure_iff.mpr fun V hv hxv => ?_
    by_contra hn
    apply core_local hx hv hxv
    refine (isMeagre_iUnion (fun i : ℕ => core_exception (S (s ++ [i])))).mono ?_
    rintro y ⟨hyV, hy⟩
    obtain ⟨i, hi⟩ := proj_child R s hy
    exact mem_iUnion.mpr ⟨i, hi, fun hc => hn ⟨y, hyV, mem_iUnion.mpr ⟨i, hc⟩⟩⟩
  · intro s x hx
    exact mem_closure_iff.mpr fun V hv hxv => nonempty_of_not_isMeagre (core_local hx hv hxv)

end Forward

omit [TopologicalSpace A] in
/-- At an input outside countably many meagre exceptional sets, every
visited open node contains a child containing the input. -/
theorem branch {U : List ℕ → Set A} {x : A} (hx : x ∈ U [])
    (step : ∀ s, x ∈ U s → ∃ i, x ∈ U (s ++ [i])) :
    ∃ w : B, ∀ n, x ∈ U (initial w n) := by
  have total (s : List ℕ) : ∃ i, x ∈ U s → x ∈ U (s ++ [i]) := by
    by_cases h : x ∈ U s
    · obtain ⟨i, hi⟩ := step s h
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun hc => (h hc).elim⟩
  choose f hf using total
  let t : ℕ → List ℕ := Nat.rec [] (fun _ s => s ++ [f s])
  let w : B := fun n => f (t n)
  have ht (n) : initial w n = t n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [initial_succ, ih]
  refine ⟨w, fun n => ?_⟩
  rw [ht]
  induction n with
  | zero => exact hx
  | succ n ih => exact hf (t n) ih

theorem scheme_nonmeagre [BaireSpace A] {U : List ℕ → Set A} (h : OpenScheme U) :
    ¬ IsMeagre {x | ∃ w : B, ∀ n, x ∈ U (initial w n)} := by
  let children (s : List ℕ) := ⋃ i : ℕ, U (s ++ [i])
  have hbad (s : List ℕ) : IsMeagre (U s \ children s) := by
    have ho : IsOpen (children s) := isOpen_iUnion fun i => h.isOpen _
    have hm := boundary_meagre ho.isClosed_compl
    rw [frontier_compl] at hm
    apply hm.mono
    intro x hx
    exact ⟨h.dense s hx.1, fun hi => hx.2 (interior_subset hi)⟩
  intro hm
  apply not_isMeagre_of_isOpen (h.isOpen []) h.root
  refine ((isMeagre_iUnion hbad).union hm).mono ?_
  intro x hx
  by_cases hb : x ∈ ⋃ s, U s \ children s
  · exact Or.inl hb
  · exact Or.inr (branch hx fun s hs => mem_iUnion.mp (show x ∈ children s from
      by_contra fun hn => hb (mem_iUnion.mpr ⟨s, hs, hn⟩)))

theorem recover {R : Set (A × B)} (hR : IsClosed R) {x : A} {w : B}
    (h : ∀ n, x ∈ closure (prefixProjection R (initial w n))) : (x,w) ∈ R := by
  rw [← hR.closure_eq]
  refine mem_closure_iff.mpr fun O ho hp => ?_
  obtain ⟨V, Z, hv, hz, hx, hw, hsub⟩ := isOpen_prod_iff.mp ho x w hp
  obtain ⟨_, ⟨a, n, rfl⟩, hwa, haz⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open hw hz
  rw [← PiNat.mem_cylinder_iff_eq.mp hwa] at haz
  obtain ⟨y, hyv, v, hvw, hR'⟩ := mem_closure_iff.mp (h n) V hv hx
  rw [mem_cyl_iff] at hvw
  simp only [initial, List.length_ofFn, List.ofFn_inj] at hvw
  have hvz : v ∈ Z := haz (PiNat.mem_cylinder_iff.mpr fun i hi => congrFun hvw ⟨i, hi⟩)
  exact ⟨(y,v), hsub ⟨hyv, hvz⟩, hR'⟩

end Category

open Category

variable [SecondCountableTopology A] [BaireSpace A]

theorem nonmeagre_projection_iff {R : Set (A × B)} (hR : IsClosed R) :
    ¬ IsMeagre (Prod.fst '' R) ↔
      ∃ U, OpenScheme U ∧ ∀ s, U s ⊆ closure (prefixProjection R s) := by
  refine ⟨projection_scheme R, ?_⟩
  rintro ⟨U, hU, hloc⟩ hm
  apply scheme_nonmeagre hU
  apply hm.mono
  rintro x ⟨w, hw⟩
  exact ⟨(x,w), recover hR (fun n => hloc _ (hw n)), rfl⟩

theorem nonmeagre_prefix_iff {E : A → List ℕ → Prop} (hE : ∀ s, IsClosed {x | E x s}) :
    ¬ IsMeagre {x | ∃ w : B, ∀ n, E x (List.ofFn fun i : Fin n => w i)} ↔
      ∃ U, OpenScheme U ∧ ∀ s, U s ⊆ {x | E x s} := by
  constructor
  · intro h
    let R : Set (A × B) := {p | ∀ n, E p.1 (initial p.2 n)}
    have hR : ¬ IsMeagre (Prod.fst '' R) := by
      intro hm
      apply h
      apply hm.mono
      rintro x ⟨w, hw⟩
      exact ⟨(x,w), hw, rfl⟩
    obtain ⟨U, hu, hl⟩ := projection_scheme R hR
    refine ⟨U, hu, fun s => (hl s).trans (closure_minimal ?_ (hE s))⟩
    rintro x ⟨w, hw, hr⟩
    have he : E x (initial w s.length) := hr s.length
    rwa [mem_cyl_iff.mp hw] at he
  · rintro ⟨U, hu, hl⟩ hm
    apply scheme_nonmeagre hu
    apply hm.mono
    rintro x ⟨w, hw⟩
    exact ⟨w, fun n => hl _ (hw n)⟩

end IU923
