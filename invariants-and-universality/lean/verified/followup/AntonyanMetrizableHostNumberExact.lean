module
public import AntonyanPaddedProfilesExact

@[expose] public section
open Set Function Filter TopologicalSpace Cardinal
open scoped Topology Classical Cardinal
universe u v
namespace IU.FixedGroupHosts
noncomputable section

theorem tailGroup_antitone {m n : ℕ} (hmn : m ≤ n) {g : FlipGroup} (h : tailGroup n g) :
    tailGroup m g := fun k hk => h k (hk.trans_le hmn)

theorem countably_many_compactification_tests {X : Type u} {Y : Type v}
    [TopologicalSpace X] [SecondCountableTopology X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {J : X → Y} (hJ : Topology.IsEmbedding J) :
    ∃ u : ℕ → C(Y,unitInterval), ScalarGenerates (fun i x => u i (J x)) := by
  obtain ⟨I,f,hf,ht⟩ := compactification_scalar_basis hJ
    (le_refl ℵ₀) (weightAtMost_aleph0_of_secondCountable X)
  let _ : Countable I := Cardinal.mk_le_aleph0_iff.mp hf
  let _ : Encodable I := Encodable.ofCountable I
  let g (n : ℕ) : C(Y,unitInterval) := match Encodable.decode (α := I) n with
    | some i => f i
    | none => ContinuousMap.const _ 0
  refine ⟨g,fun x U hU hx => ?_⟩
  obtain ⟨i,hi,hi'⟩ := ht x U hU hx
  refine ⟨Encodable.encode i,?_,?_⟩
  · simpa only [g,Encodable.encodek] using hi
  · intro y hy
    simpa only [g,Encodable.encodek] using hi' y hy

theorem countably_many_compact_host_tests (H : CompactActionHost.{u}) (hm : H.metrizable) :
    ∃ u : ℕ → @ContinuousMap H.carrier unitInterval H.topology inferInstance,
      @ScalarGenerates H.carrier H.topology ℕ (fun i x => u i x) := by
  let _ : TopologicalSpace H.carrier := H.topology
  let _ : CompactSpace H.carrier := H.compact
  let _ : T2Space H.carrier := H.separated
  let _ : MetrizableSpace H.carrier := hm
  let _ : MetricSpace H.carrier := TopologicalSpace.metrizableSpaceMetric _
  exact countably_many_compactification_tests Topology.IsEmbedding.id

theorem compact_hosts_cover_flips_lower {I : Type u} (H : I → CompactActionHost.{v})
    (hM : ∀ i, (H i).metrizable)
    (hC : ∀ f : Modulus, ∃ i, (H i).receives (compactFlipAction f)) :
    Cardinal.lift.{u} dominatingNumber ≤ Cardinal.mk I := by
  choose t ht using fun i => countably_many_compact_host_tests (H i) (hM i)
  have hz (i : I) (k n : ℕ) : letI := (H i).topology
    ∃ m : ℕ, ∀ g, tailGroup m g → ∀ y : (H i).carrier,
      dist (t i k ((H i).action.act g y)) (t i k y) ≤ gridTestBudget n := by
    let _ : TopologicalSpace (H i).carrier := (H i).topology
    let _ : CompactSpace (H i).carrier := (H i).compact
    exact compact_scalar_tail (H i).action (t i k) _ (gridTestBudget_pos n)
  choose m hm using hz
  let d (p : I × ℕ) : Modulus := m p.1 p.2
  have hd : ∀ f : Modulus, ∃ p, ∀ᶠ n in atTop, f n ≤ d p n := by
    intro f
    by_contra! h
    obtain ⟨i,J,hJ,hE⟩ := hC f
    let _ : TopologicalSpace (H i).carrier := (H i).topology
    let _ : T2Space (H i).carrier := (H i).separated
    have he (k : ℕ) : t i k (J (Sum.inl 0)) = t i k (J (Sum.inl 1)) :=
      scalar_flip_endpoints_equal (H i).action (t i k) f (m i k) J hJ.continuous hE (hm i k)
        (fun hc => h (i,k) (hc.mono fun _ hn => not_lt_of_ge hn))
    have hn : J (Sum.inl 0) ≠ J (Sum.inl 1) := by
      intro he
      exact zero_ne_one (Sum.inl.inj (hJ.injective he))
    obtain ⟨k,hk⟩ := scalarGenerates_separates (ht i) hn
    exact hk (he k)
  have hLe := dominatingNumber_index_le d hd
  rw [Cardinal.mk_prod] at hLe
  simp only [Cardinal.lift_id',Cardinal.mk_nat,Cardinal.lift_aleph0] at hLe
  by_contra! h
  have hc : ℵ₀ < Cardinal.lift.{u} dominatingNumber := by
    rw [← Cardinal.lift_aleph0.{u,0},Cardinal.lift_lt]
    exact dominatingNumber_uncountable
  exact (Cardinal.mul_lt_of_lt hc.le h hc).not_ge hLe

/-- The same countable-weight receiving family works for every second-countable
    compactifiable action, not only the compact guests that prove the lower bound. -/
theorem second_countable_compactifiable_cover_upper :
    ∃ (I : Type) (H : I → CompactActionHost.{0}), Cardinal.mk I = dominatingNumber ∧
      (∀ i, (H i).metrizable) ∧
      ∀ (X : Type u) (t : TopologicalSpace X), letI := t
        ∀ A : FixedAction X, SecondCountableTopology X →
          (∃ C : CompactActionHost.{v}, C.receives A) → ∃ i, (H i).receives A := by
  obtain ⟨D,hD,hdom⟩ := dominatingNumber_attained
  let M (d : D) (q : FiniteModifications d.val × ℕ) := q.1.val
  let H (d : D) := padHost (P := Empty) (M d)
  refine ⟨D,H,hD,?_,?_⟩
  · intro d
    let _ : Countable (FiniteModifications d.val) := (finiteModifications_countable _).to_subtype
    exact padHost_metric (M d)
  · intro X t A hs hC
    let _ : TopologicalSpace X := t
    let _ : SecondCountableTopology X := hs
    obtain ⟨C,J,hJ,heq⟩ := hC
    let _ : TopologicalSpace C.carrier := C.topology
    let _ : CompactSpace C.carrier := C.compact
    let _ : T2Space C.carrier := C.separated
    let _ : T2Space X := hJ.t2Space
    obtain ⟨u,hu⟩ := countably_many_compactification_tests hJ
    choose m hm using fun k => scalarProfile_exists C.action (u k)
    obtain ⟨p,hp⟩ := countable_menu_eventual_bound m
    obtain ⟨d,hd,hd'⟩ := hdom p
    let j (k : ℕ) : FiniteModifications d × ℕ :=
      (⟨fun n => max (m k n) (d n),((hp k).and hd').mono fun n hn => max_eq_right (hn.1.trans hn.2)⟩,k)
    let e : ℕ ↪ (FiniteModifications d × ℕ) := ⟨j,fun _ _ he => congrArg Prod.snd he⟩
    refine ⟨⟨d,hd⟩,allocate_profiles (P := Empty) (M ⟨d,hd⟩) A C.action J hJ.continuous
      heq u hu e ?_⟩
    intro k n g hg y
    exact hm k n g (tailGroup_antitone (le_max_left _ _) hg) y

#print axioms second_countable_compactifiable_cover_upper
#print axioms compact_hosts_cover_flips_lower
end
end IU.FixedGroupHosts
