import IU225Wiring
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Shuffle
open IU225.Avoid IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

variable {A B : ListCode M} {U d a b : M.obj} {r s : Real M}

theorem tape_le (m : Routing A B U d) (h : Linked U d r s) (y) (hy : B.Pos y)
    (z : Real M) : TLe (row s y) z ↔ ∀ x, Fibre U d y x → TLe (row r x) z := by
  obtain ⟨f,e⟩ := sortExists _ _ (counted m hy)
  have hf := fun i hi => bundle_iff.mp (e.1.1 i hi)
  have w : Weave r (row s y) f (width U d y) := by
    intro i hi k
    have t := h _ k (hf i hi).1
    rw [send] at t
    simp only [(hf i hi).2,place,rank_at e hi] at t
    unfold Has at t
    simp only [bit,row_spec,t]
  apply (weave_le r f _ (nonzero m hy) _ w z).trans
  constructor
  · intro p x hx
    obtain ⟨i,hi,rfl⟩ := e.1.2.2 _ (bundle_iff.mpr hx)
    exact p i hi
  · exact fun p i hi => p _ (hf i hi)

theorem realize (m : Routing A B U d) (h : Linked U d r s)
    (u : Draw A r a) (v : Draw B s b) : Decodes B U d a b := by
  intro y hy
  refine ⟨join (B.baseAt (lo y)) (row s y),v.2 y hy,⟨join_l _ _,?_⟩,?_⟩
  · intro i hi x hx
    have l := m.legal i hi.1
    rw [hi.2] at l
    apply (sameDegree (hx.symm.trans (u.2 i (m.sub i hi.1)))).trans
    exact join_le (TLe.trans l (join_l _ _)) ((tape_le m h y hy _).mp (join_r _ _) i hi)
  · intro z hz
    refine join_le hz.1 ((tape_le m h y hy z).mpr ?_)
    exact fun i hi => (join_r _ _).trans (hz.2 i hi _ (u.2 i (m.sub i hi.1)))

theorem uniqueDecode {c : M.obj} (p : Exact B b) (q : Exact B c)
    (u : Decodes B U d a b) (v : Decodes B U d a c) : b = c := by
  apply M.ext
  intro t
  rw [p t,q t]
  constructor
  · rintro ⟨i,hi,e⟩
    exact ⟨i,hi,by rw [e,joinAt_unique (u i hi) (v i hi)]⟩
  · rintro ⟨i,hi,e⟩
    exact ⟨i,hi,by rw [e,joinAt_unique (u i hi) (v i hi)]⟩

/-- The original ordered product law on every model test. There is no
permutation hypothesis on this map, and no external countability bound. -/
theorem transport (A B : ListCode M) : ProductTransport A B := by
  intro U d sub maps legal onto finite T
  have m : Routing A B U d := ⟨sub,maps,legal,onto,finite⟩
  apply full_link m
  intro r s h
  constructor
  · intro p b v
    obtain ⟨a,u⟩ := draw_exists A r
    exact p a u b v.1 (realize m h u v)
  · intro p a u b hb w
    obtain ⟨c,v⟩ := draw_exists B s
    rw [uniqueDecode hb v.1 w (realize m h u v)]
    exact p c v

theorem sufficient_numeric (h : ∃ d v, Numeric A B d v) : RKImage A B :=
  ((numeric_iff _ _).mpr h).elim (sufficient (transport A B))

theorem numeric_of_extraction (e : PrincipalExtraction A B) :
    RKImage A B ↔ ∃ d v, Numeric A B d v :=
  ⟨Avoid.necessary e,sufficient_numeric⟩

theorem conditional (M : Model.{u})
    (e : AD M → ∀ A B : ListCode M, PrincipalExtraction A B) : PrintedNumeric M :=
  fun ad A B => numeric_of_extraction (e ad A B)
end IU225.Shuffle
