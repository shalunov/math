import IUPrintedErasureRecordBorelStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory TopologicalSpace
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
variable {b : Ordinal.{u}} {r : Rank b}

abbrev ShortRaw (r : Rank b) := ∀ q : Before r,ℕ→PlacementRecord q.1→Bool
abbrev RawLetter (r : Rank b) := PlacementRecord r→Bool

def cutRaw (r : Rank b) (x : RawPlacementPresentation b) : ShortRaw r := fun q=>x q.1

def padRaw (r : Rank b) (p : ShortRaw r) : RawPlacementPresentation b :=
  fun q=>if h : q.1<r.1 then p ⟨q,h⟩ else fun _ _=>false

theorem cutRaw_measurable (r : Rank b) : Measurable (cutRaw r) := by
  apply Measurable.of_eval
  intro q
  exact measurable_pi_apply q.1

theorem padRaw_measurable (r : Rank b) : Measurable (padRaw r) := by
  apply Measurable.of_eval
  intro q
  by_cases h : q.1<r.1
  · simpa only [padRaw,dite_eq_left h] using measurable_pi_apply (⟨q,h⟩ : Before r)
  · simpa only [padRaw,dite_eq_right h] using measurable_const
      (a:=fun (_ : ℕ) (_ : PlacementRecord q)=>false)

theorem letterEq_of_agrees_through (x y : RawPlacementPresentation b) (q : Rank b)
    (h : ∀ t : Rank b,t.1≤q.1→x t=y t) : ∀ i,placementLetterEq x y q i i := by
  revert h
  induction q using (placementRankWF b).induction with
  | h q ih =>
    intro h i
    rw [placementLetterEq_unfold,h q le_rfl]
    exact ⟨fun P hp=>⟨P,hp,recordMatch_refl (fun t j=>ih t.1 t.2
      (fun s hs=>h s (hs.trans t.2.le)) j) P⟩,
      fun P hp=>⟨P,hp,recordMatch_refl (fun t j=>ih t.1 t.2
      (fun s hs=>h s (hs.trans t.2.le)) j) P⟩⟩

theorem letterEq_cut_pad (x : RawPlacementPresentation b) (q : Before r) (i : ℕ) :
    placementLetterEq (padRaw r (cutRaw r x)) x q.1 i i :=
  letterEq_of_agrees_through _ _ _ (fun s hs=>by simp [padRaw,cutRaw,hs.trans_lt q.2]) i

theorem rosterLe_trans {x y z : RawPlacementPresentation b} {q : Rank b}
    (hxy : PlacementRosterLe x y q) (hyz : PlacementRosterLe y z q) :
    PlacementRosterLe x z q := by
  intro i
  obtain ⟨j,h⟩ := hxy i
  obtain ⟨k,g⟩ := hyz j
  exact ⟨k,letterEq_trans _ _ _ _ _ _ _ h g⟩

def isPrefixRoster (p : ShortRaw r) (x : RawPlacementPresentation b) : Prop :=
  ∀ q : Before r, PlacementRosterLe (padRaw r p) x q.1 ∧ PlacementRosterLe x (padRaw r p) q.1

theorem isPrefixRoster_cut (x : RawPlacementPresentation b) : isPrefixRoster (cutRaw r x) x :=
  fun q=>⟨fun i=>⟨i,letterEq_cut_pad x q i⟩,
    fun i=>⟨i,letterEq_flip _ _ _ _ _ (letterEq_cut_pad x q i)⟩⟩

theorem sharedPrefix_from_hasPrefix {p : ShortRaw r} {x y : RawPlacementPresentation b}
    (hx : isPrefixRoster p x) (hy : isPrefixRoster p y) :
    ∀ q : Before r,PlacementRosterLe x y q.1 ∧ PlacementRosterLe y x q.1 :=
  fun q=>⟨rosterLe_trans (hx q).2 (hy q).1,rosterLe_trans (hy q).2 (hx q).1⟩

/-- The extensional membership bits of an actual letter on a specified prefix. -/
def readLetterOn (p : ShortRaw r) (x : RawPlacementPresentation b) (i : ℕ) : RawLetter r :=
  fun P=>decide (∃ Q : PlacementRecord r,x r i Q=true ∧
    PlacementRecord.Match (fun q=>placementLetterEq (padRaw r p) x q.1) P Q)

theorem readLetterOn_cut (x : RawPlacementPresentation b) (i : ℕ) (P : PlacementRecord r) :
    readLetterOn (cutRaw r x) x i P=true ↔ normalizedMember x r i P := by
  simp only [readLetterOn,decide_eq_true_eq,normalizedMember]
  have h (q : Before r) (j k : ℕ) :
      placementLetterEq (padRaw r (cutRaw r x)) x q.1 j k ↔ placementLetterEq x x q.1 j k :=
    ⟨fun h=>letterEq_trans _ _ _ _ _ _ _ (letterEq_flip _ _ _ _ _ (letterEq_cut_pad x q j)) h,
     fun h=>letterEq_trans _ _ _ _ _ _ _ (letterEq_cut_pad x q j) h⟩
  constructor
  · rintro ⟨Q,hQ,hP⟩
    exact ⟨Q,hQ,hP.1,hP.2.imp fun _ _ H=>⟨H.1,(h _ _ _).mp H.2⟩⟩
  · rintro ⟨Q,hQ,hP⟩
    exact ⟨Q,hQ,hP.1,hP.2.imp fun _ _ H=>⟨H.1,(h _ _ _).mpr H.2⟩⟩

theorem readLetterOn_eq_of_letterEq (p : ShortRaw r) (x y : RawPlacementPresentation b) (i j : ℕ)
    (h : placementLetterEq x y r i j) : readLetterOn p x i=readLetterOn p y j := by
  funext P
  have H := (placementLetterEq_unfold _ _ _ _ _).mp h
  rw [Bool.eq_iff_iff]
  simp only [readLetterOn,decide_eq_true_eq]
  constructor
  · rintro ⟨Q,hQ,hP⟩
    obtain ⟨U,hU,hQU⟩ := H.1 Q hQ
    exact ⟨U,hU,recordMatch_trans (fun q i j k=>letterEq_trans _ _ _ q.1 i j k) hP hQU⟩
  · rintro ⟨U,hU,hP⟩
    obtain ⟨Q,hQ,hQU⟩ := H.2 U hU
    exact ⟨Q,hQ,recordMatch_trans (fun q i j k=>letterEq_trans _ _ _ q.1 i j k) hP
      (recordMatch_flip (fun q i j=>letterEq_flip _ _ q.1 i j) hQU)⟩

section Measurability
variable [Countable (Rank b)] {X : Type*} [MeasurableSpace X]

theorem rosterLe_measurable {f g : X→RawPlacementPresentation b} (hf : Measurable f) (hg : Measurable g)
    (q : Rank b) : MeasurableSet {z | PlacementRosterLe (f z) (g z) q} := by
  have eq : {z | PlacementRosterLe (f z) (g z) q} =
      ⋂ i : ℕ, ⋃ j : ℕ,{z | placementLetterEq (f z) (g z) q i j} := Set.ext fun z=>by
    simp [PlacementRosterLe]
  rw [eq]
  exact MeasurableSet.iInter fun i=>MeasurableSet.iUnion (letterEq_measurable hf hg q i)

theorem isPrefixRoster_measurable {f : X→ShortRaw r} {g : X→RawPlacementPresentation b}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {z | isPrefixRoster (f z) (g z)} := by
  have eq : {z | isPrefixRoster (f z) (g z)} =
      ⋂ q : Before r, ({z | PlacementRosterLe (padRaw r (f z)) (g z) q.1} ∩
        {z | PlacementRosterLe (g z) (padRaw r (f z)) q.1}) := Set.ext fun z=>by simp [isPrefixRoster]
  rw [eq]
  exact MeasurableSet.iInter fun q=>(rosterLe_measurable ((padRaw_measurable r).comp hf) hg q.1).inter
    (rosterLe_measurable hg ((padRaw_measurable r).comp hf) q.1)

theorem readLetterOn_measurable {f : X→ShortRaw r} {g : X→RawPlacementPresentation b}
    (hf : Measurable f) (hg : Measurable g) (i : ℕ) :
    Measurable (fun z=>readLetterOn (f z) (g z) i) := by
  apply Measurable.of_eval
  intro P
  have h : MeasurableSet {z | readLetterOn (f z) (g z) i P=true} := by
    simp only [readLetterOn, decide_eq_true_eq]
    exact measurableSet_exists_countable_readout _ (fun Q=>(raw_record_read_measurable hg r i Q).inter
      (recordMatch_measurable (fun z q=>placementLetterEq (padRaw r (f z)) (g z) q.1)
        (fun q=>letterEq_measurable ((padRaw_measurable r).comp hf) hg q.1) P Q))
  intro s _
  have eq : (fun z=>readLetterOn (f z) (g z) i P) ⁻¹' s =
      (⋃ t : s, {z | readLetterOn (f z) (g z) i P = t.1}) := Set.ext fun z=>by
    exact ⟨fun h=>mem_iUnion.mpr ⟨⟨_,h⟩,rfl⟩,fun hz=>by
      obtain ⟨⟨t,ht⟩,he⟩ := mem_iUnion.mp hz
      change readLetterOn (f z) (g z) i P=t at he
      change readLetterOn (f z) (g z) i P∈s
      simpa only [he] using ht⟩
  rw [eq]
  apply MeasurableSet.iUnion
  rintro ⟨t,_⟩
  change MeasurableSet {z | readLetterOn (f z) (g z) i P=t}
  cases t
  · have eq : {z | readLetterOn (f z) (g z) i P = false} =
        {z | readLetterOn (f z) (g z) i P = true}ᶜ := Set.ext fun z=>by simp
    exact eq ▸ h.compl
  · exact h

end Measurability
end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.readLetterOn_measurable
