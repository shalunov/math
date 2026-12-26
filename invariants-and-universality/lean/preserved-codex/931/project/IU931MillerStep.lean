import IU931PairMeagre

/-! Miller's finite extension step (Lemma 3.7). Relative density is used
only on pair spaces on which the old finite pattern is realizable. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set Function Filter TopologicalSpace Topology CubeTrace
open scoped Topology

private def bits (p : Grid × Grid) (z : ℕ × ℕ) : Bool × Bool :=
  (p.1 z.1 z.2, p.2 z.1 z.2)

private def orient (e : Bool) (v : Bool × Bool) := if e then v.swap else v

private theorem orient_double (e : Bool) (v : Bool × Bool) : orient e (orient e v) = v := by
  cases e <;> rfl

private theorem finite_window {U : Set (Grid × Grid)} (ho : IsOpen U) {p : Grid × Grid}
    (hp : p ∈ U) : ∃ W : Set (ℕ × ℕ), W.Finite ∧
      ∀ q : Grid × Grid, (∀ z ∈ W, bits q z = bits p z) → q ∈ U := by
  by_contra h
  have bad (n : ℕ) : ∃ q : Grid × Grid,
      (∀ z ∈ Iio n ×ˢ Iio n, bits q z = bits p z) ∧ q ∉ U := by
    by_contra no
    exact h ⟨_, (Set.finite_Iio n).prod (Set.finite_Iio n),
      fun q he => by_contra fun hn => no ⟨q, he, hn⟩⟩
  choose q he no using bad
  have first : Tendsto (fun n => (q n).1) atTop (𝓝 p.1) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b =>
      tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_gt_atTop a, eventually_gt_atTop b] with n ha hb
    exact congrArg Prod.fst (he n (a,b) ⟨ha,hb⟩)
  have second : Tendsto (fun n => (q n).2) atTop (𝓝 p.2) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b =>
      tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_gt_atTop a, eventually_gt_atTop b] with n ha hb
    exact congrArg Prod.snd (he n (a,b) ⟨ha,hb⟩)
  obtain ⟨n, hn⟩ := ((first.prodMk_nhds second).eventually (ho.eventually_mem hp)).exists
  exact no n hn

private theorem dense_match {i : ℕ} {F : Set (ℕ × ℕ)} {U : Set (Grid × Grid)}
    (hd : Dense ((Subtype.val : fixedDifference i F → Grid × Grid) ⁻¹' U))
    (p : Grid × Grid) (hp : p ∈ fixedDifference i F) (T : Set (ℕ × ℕ)) (ht : T.Finite) :
    ∃ q ∈ fixedDifference i F, q ∈ U ∧ ∀ z ∈ T, bits q z = bits p z := by
  let : Finite T := ht.to_subtype
  have ho : IsOpen {q : Grid × Grid | ∀ z ∈ T, bits q z = bits p z} := by
    rw [show {q : Grid × Grid | ∀ z ∈ T, bits q z = bits p z} =
      ⋂ z : T, {q | bits q z.val = bits p z.val} by ext q; simp]
    apply isOpen_iInter_of_finite
    intro z
    have c : Continuous (fun q : Grid × Grid => bits q z.val) :=
      ((continuous_apply z.val.2).comp ((continuous_apply z.val.1).comp continuous_fst)).prodMk
        ((continuous_apply z.val.2).comp ((continuous_apply z.val.1).comp continuous_snd))
    exact (isOpen_discrete {bits p z.val}).preimage c
  obtain ⟨q,hq,hu⟩ := hd.inter_open_nonempty _ (ho.preimage continuous_subtype_val)
    ⟨⟨p,hp⟩, fun _ _ => rfl⟩
  exact ⟨q.val,q.property,hu,hq⟩

private abbrev Pattern (S : Set (ℕ × ℕ)) :=
  {F : Set (ℕ × ℕ) // F ⊆ S} × (S → Bool × Bool) × Bool

private def matchesPattern {S : Set (ℕ × ℕ)} (i : ℕ) (α : Pattern S) (T : Set (ℕ × ℕ))
    (t : ℕ × ℕ → Bool × Bool) (p : Grid × Grid) : Prop :=
  p ∈ fixedDifference i α.1.val ∧ (∀ z : S, bits p z.val = α.2.1 z) ∧
    ∀ z ∈ T \ S, bits p z = orient α.2.2 (t z)

private theorem force_patterns (i : ℕ) (U : Set (ℕ × ℕ) → Set (Grid × Grid))
    (op : ∀ F, IsOpen (U F))
    (de : ∀ F, F.Finite → Dense ((Subtype.val : fixedDifference i F → Grid × Grid) ⁻¹' U F))
    {S : Set (ℕ × ℕ)} (fin : S.Finite) (L : Set (Pattern S)) (hL : L.Finite) :
    ∃ (T : Set (ℕ × ℕ)) (t : ℕ × ℕ → Bool × Bool), T.Finite ∧ S ⊆ T ∧
      (∀ z, z.1 < i → (t z).1 = (t z).2) ∧
      ∀ α ∈ L, ∀ p, matchesPattern i α T t p → p ∈ U α.1.val := by
  classical
  induction L, hL using Set.Finite.induction_on with
  | empty =>
    exact ⟨S, fun _ => (false,false), fin, Subset.rfl, fun _ _ => rfl, fun _ h => h.elim⟩
  | @insert α L _ _ ih =>
    obtain ⟨T, t, hT, sub, low, old⟩ := ih
    by_cases possible : ∃ p, matchesPattern i α T t p
    · obtain ⟨p, hp⟩ := possible
      obtain ⟨q, hq, hu, hagree⟩ := dense_match (de _ (fin.subset α.1.property)) p hp.1 T hT
      obtain ⟨W, hW, covers⟩ := finite_window (op _) hu
      let t' := fun z => if z ∈ T then t z else orient α.2.2 (bits q z)
      refine ⟨T ∪ W, t', hT.union hW, sub.trans subset_union_left, ?_, ?_⟩
      · intro z hz
        by_cases h : z ∈ T
        · simpa only [t', ite_eq_left h] using low z hz
        · have eq : q.1 z.1 z.2 = q.2 z.1 z.2 :=
            by_contra fun ne => h (sub (α.1.property ((hq z).mp ⟨hz,ne⟩)))
          simp [t', h, orient, bits, eq]
      · intro β hb r hr
        have prior : matchesPattern i β T t r := by
          refine ⟨hr.1, hr.2.1, fun z hz => ?_⟩
          simpa only [t', ite_eq_left hz.1] using hr.2.2 z ⟨Or.inl hz.1,hz.2⟩
        rcases Set.mem_insert_iff.mp hb with e | h
        · subst β
          apply covers r
          intro z hz
          by_cases ht : z ∈ T
          · rw [hagree z ht]
            by_cases hs : z ∈ S
            · exact (prior.2.1 ⟨z,hs⟩).trans (hp.2.1 ⟨z,hs⟩).symm
            · exact (prior.2.2 z ⟨ht,hs⟩).trans (hp.2.2 z ⟨ht,hs⟩).symm
          · simpa only [t', ite_eq_right ht, orient_double] using
              hr.2.2 z ⟨Or.inr hz, fun hs => ht (sub hs)⟩
        · exact old β h r prior
    · refine ⟨T, t, hT, sub, low, ?_⟩
      intro β hb p hp
      rcases Set.mem_insert_iff.mp hb with e | h
      · subst β
        exact (possible ⟨p,hp⟩).elim
      · exact old _ h p hp

/-- A common finite extension forces membership in every prescribed relative
dense open set for all old patterns and both orders of the pair. -/
theorem miller_step (U : ℕ → Set (ℕ × ℕ) → ℕ → Set (Grid × Grid))
    (op : ∀ i F n, IsOpen (U i F n))
    (de : ∀ i F n, F.Finite → Dense ((Subtype.val : fixedDifference i F → Grid × Grid) ⁻¹' U i F n))
    (i n : ℕ) (S : Set (ℕ × ℕ)) (fin : S.Finite) :
    ∃ (T : Set (ℕ × ℕ)) (t : Bool → Grid), T.Finite ∧ S ⊆ T ∧
      (∀ a b, a < i → t false a b = t true a b) ∧
      ∀ (F : Set (ℕ × ℕ)), F ⊆ S → ∀ (p : Grid × Grid), p ∈ fixedDifference i F →
        ∀ (e : Bool), (∀ a b, (a,b) ∈ T \ S →
          p.1 a b = t e a b ∧ p.2 a b = t (!e) a b) → p ∈ U i F n := by
  let : Finite S := fin.to_subtype
  let : Finite {F : Set (ℕ × ℕ) // F ⊆ S} := fin.powerset.to_subtype
  obtain ⟨T, t, hT, sub, low, good⟩ :=
    force_patterns i (fun F => U i F n) (fun F => op i F n) (fun F => de i F n)
      fin univ finite_univ
  refine ⟨T, fun e a b => if e then (t (a,b)).2 else (t (a,b)).1, hT, sub,
    fun a b hab => low (a,b) hab, ?_⟩
  intro F hF p hp e he
  refine good ⟨⟨F,hF⟩, fun z => bits p z.val, e⟩ (mem_univ _) p ⟨hp, fun _ => rfl, ?_⟩
  rintro ⟨a,b⟩ hab
  have hh := he a b hab
  cases e <;> exact Prod.ext hh.1 hh.2

end InvariantsUniversality.ProductsAndOrbit931
