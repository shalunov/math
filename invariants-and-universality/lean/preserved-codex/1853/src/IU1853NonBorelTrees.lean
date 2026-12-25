import IU1853BinaryTypes

open Set Function Filter MeasureTheory TopologicalSpace
open scoped Topology

namespace InvariantsUniversality.Return.CountableSeparation

/-- A parameter records a relation on pairs of finite strings. A node
belongs to the section exactly when all pairs of its prefixes with the
input prefixes are recorded. See Marker, Descriptive Set Theory, §5.1. -/
noncomputable def wfSectionCode (p x : BaireCode) (t : List ℕ) : Bool := by
  classical
  exact decide (∀ n ≤ t.length, p (Encodable.encode (stem x n,t.take n)) = 1)

theorem wfSectionCode_mem (p x : BaireCode) (t : List ℕ) :
    t ∈ bitSubset (wfSectionCode p x) ↔
      ∀ n ≤ t.length, p (Encodable.encode (stem x n,t.take n)) = 1 := by
  classical
  exact decide_eq_true_iff

theorem wfSectionCode_isTree (p x : BaireCode) : NatTree (bitSubset (wfSectionCode p x)) := by
  intro s t h ht
  apply (wfSectionCode_mem p x s).2
  intro n hn
  have hm := (wfSectionCode_mem p x t).1 ht n (hn.trans h.length_le)
  obtain ⟨r,rfl⟩ := h
  rwa [List.take_append_of_le_length hn] at hm

/-- Fixing the input prefix fixes the finitely many parameter positions
read at a node. This works also when the two inputs coincide. -/
theorem wfSectionCode_diagonal_continuous :
    Continuous (fun p : BaireCode => wfSectionCode p p) := by
  apply continuous_pi
  intro t
  apply continuous_iff_continuousAt.2
  intro p
  have hbit (k : ℕ) : ∀ᶠ q in 𝓝 p, q k = p k :=
    ((isOpen_discrete ({p k} : Set ℕ)).preimage
      (continuous_apply (A := fun _ : ℕ => ℕ) k)).mem_nhds rfl
  have hstem (n : ℕ) : ∀ᶠ q in 𝓝 p, stem q n = stem p n := by
    have h : ∀ᶠ q in 𝓝 p, ∀ i : Fin n, q i.val = p i.val :=
      eventually_all.2 (fun i => hbit i.val)
    filter_upwards [h] with q hq
    exact congrArg List.ofFn (funext hq)
  have hfixed : ∀ᶠ q in 𝓝 p, ∀ n ≤ t.length,
      q (Encodable.encode (stem q n,t.take n)) = p (Encodable.encode (stem p n,t.take n)) := by
    apply (eventually_all_finite (finite_le_nat t.length)).2
    intro n _
    filter_upwards [hstem n,hbit (Encodable.encode (stem p n,t.take n))] with q hs hb
    rwa [hs]
  refine (continuousAt_const (y := wfSectionCode p p t)).congr ?_
  filter_upwards [hfixed] with q hq
  apply Bool.eq_iff_iff.2
  change t ∈ bitSubset (wfSectionCode p p) ↔ t ∈ bitSubset (wfSectionCode q q)
  rw [wfSectionCode_mem,wfSectionCode_mem]
  exact ⟨fun hp n hn => (hq n hn).trans (hp n hn),
    fun h n hn => (hq n hn).symm.trans (h n hn)⟩

theorem wfSectionCode_take (x : BaireCode) {n m : ℕ} (h : n ≤ m) :
    (stem x m).take n = stem x n := by
  apply List.ext_getElem
  · simp only [stem,List.length_take,List.length_ofFn,min_eq_left h]
  · intro i hi hi'
    simp only [stem,List.getElem_take,List.getElem_ofFn]

/-- Points with successively longer matching prefixes converge to the
specified branch. -/
theorem wfSectionCode_tendsto {x : BaireCode} {u : ℕ → BaireCode}
    (h : ∀ n, stem (u n) n = stem x n) : Tendsto u atTop (𝓝 x) := by
  apply tendsto_pi_nhds.2
  intro i
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop i] with n hn
  have he := List.ofFn_injective (h n)
  exact (congrFun he ⟨i,hn⟩).symm

/-- The graph of a continuous parametrization supplies a closed
projection representation. The empty analytic set uses the empty graph. -/
theorem wfSectionCode_closed_projection {D : Set BaireCode} (hD : AnalyticSet D) :
    ∃ F : Set (BaireCode × BaireCode), IsClosed F ∧
      ∀ x, x ∈ D ↔ ∃ y, (x,y) ∈ F := by
  rw [AnalyticSet] at hD
  rcases hD with rfl | ⟨f,hf,rfl⟩
  · exact ⟨∅,isClosed_empty,by simp⟩
  · exact ⟨{q | f q.2 = q.1},isClosed_eq (hf.comp continuous_snd) continuous_fst,
      fun _ => Iff.rfl⟩

/-- Record precisely those pairs of equal-length prefixes which have a
common extension in F. A branch in the section recovers a point of F
by closedness, and every point of F supplies a branch. -/
theorem wfSectionCode_universal {D : Set BaireCode} (hD : AnalyticSet D) :
    ∃ p : BaireCode, ∀ x, x ∈ D ↔
      ∃ y : BaireCode, ∀ n, stem y n ∈ bitSubset (wfSectionCode p x) := by
  classical
  obtain ⟨F,hF,hproj⟩ := wfSectionCode_closed_projection hD
  let R (k : ℕ) : Prop := ∃ a b : BaireCode, (a,b) ∈ F ∧
    ∃ n : ℕ, Encodable.encode (stem a n,stem b n) = k
  let p : BaireCode := fun k => if R k then 1 else 0
  have read (k : ℕ) : p k = 1 ↔ R k := by simp [p]
  refine ⟨p,?_⟩
  intro x
  rw [hproj]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨y,fun m => (wfSectionCode_mem _ _ _).2 ?_⟩
    intro n hn
    have hn' : n ≤ m := by simpa only [stem,List.length_ofFn] using hn
    rw [wfSectionCode_take y hn',read]
    exact ⟨x,y,hy,n,rfl⟩
  · rintro ⟨y,hy⟩
    have hit (n : ℕ) : ∃ a b : BaireCode, (a,b) ∈ F ∧
        stem a n = stem x n ∧ stem b n = stem y n := by
      have h := (wfSectionCode_mem _ _ _).1 (hy n) n (by simp [stem])
      rw [wfSectionCode_take y le_rfl,read] at h
      obtain ⟨a,b,hab,m,hm⟩ := h
      have he := Prod.mk.inj (Encodable.encode_injective hm)
      have hmn : m = n := by
        simpa only [stem,List.length_ofFn] using congrArg List.length he.1
      subst m
      exact ⟨a,b,hab,he⟩
    choose a b hab ha hb using hit
    exact ⟨y,hF.mem_of_tendsto
      ((wfSectionCode_tendsto ha).prodMk_nhds (wfSectionCode_tendsto hb))
      (Eventually.of_forall hab)⟩

/-- No ambient Borel set can agree with well-foundedness on tree codes.
The diagonal preimage would itself be analytic and hence a section
of the universal ill-founded relation. -/
theorem wf_no_borel_reader {C : Set (List ℕ → Bool)} (hc : MeasurableSet C)
    (hread : ∀ a : List ℕ → Bool, NatTree (bitSubset a) →
      (a ∈ C ↔ WellFoundedTree (bitSubset a))) : False := by
  let D := (fun p : BaireCode => wfSectionCode p p) ⁻¹' C
  have hD : AnalyticSet D := (hc.preimage wfSectionCode_diagonal_continuous.measurable).analyticSet
  obtain ⟨p,hp⟩ := wfSectionCode_universal hD
  have h : p ∈ D ↔ p ∉ D :=
    (hread _ (wfSectionCode_isTree p p)).trans (not_congr (hp p).symm)
  exact iff_not_self h

#print axioms wfSectionCode_mem
#print axioms wfSectionCode_isTree
#print axioms wfSectionCode_diagonal_continuous
#print axioms wfSectionCode_take
#print axioms wfSectionCode_tendsto
#print axioms wfSectionCode_closed_projection
#print axioms wfSectionCode_universal
#print axioms wf_no_borel_reader

end InvariantsUniversality.Return.CountableSeparation
