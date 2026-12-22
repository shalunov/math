
section OpenRankCarrier

variable {X : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem obs_continuous (n : ℕ) : Continuous (obs n) :=
  (continuous_of_discreteTopology (f := fun w : Word n => ((rank n w).val : ℝ))).comp (pref_cont n)

private theorem obs_all_of_one {a b : Tape} {n : ℕ} (hh : obs n a < obs n b) :
    ∀ m, obs m a ≤ obs m b := by
  have h0 : rank n (pref n a) < rank n (pref n b) := by
    change ((rank n (pref n a)).val : ℝ) < ((rank n (pref n b)).val : ℝ) at hh
    exact_mod_cast hh
  have hn := (rank n).lt_iff_lt.mp h0
  obtain ⟨i,he,hlt⟩ : Pi.Lex (· < ·) (fun {_:Fin n} => (· < ·)) (pref n a) (pref n b) := hn
  change a i < b i at hlt
  intro m
  by_cases hi : (i : ℕ) < m
  · have hm : toLex (pref m a) < toLex (pref m b) := by
      refine ⟨⟨i,hi⟩,fun k hk => ?_,hlt⟩
      have hkn : (k : ℕ) < n := (show (k : ℕ) < (i : ℕ) from hk).trans i.isLt
      exact he ⟨k,hkn⟩ hk
    change ((rank m (pref m a)).val : ℝ) ≤ ((rank m (pref m b)).val : ℝ)
    exact_mod_cast ((rank m).strictMono hm).le
  · have hm : pref m a = pref m b := by
      funext k
      have hk : (k : ℕ) < (i : ℕ) := k.isLt.trans_le (le_of_not_gt hi)
      exact he ⟨k,hk.trans i.isLt⟩ hk
    exact le_of_eq (congrArg (fun w : Word m => ((rank m w).val : ℝ)) hm)

private def rankIncrease : Set (D × D) := {z | ∃ n, obs n z.1.1 < obs n z.2.1}

private theorem rankIncrease_open : IsOpen rankIncrease := by
  have he : rankIncrease = ⋃ n : ℕ, {z : D × D | obs n z.1.1 < obs n z.2.1} := by
    ext z
    exact (mem_iUnion (x := z) (s := fun n : ℕ => {w : D × D | obs n w.1.1 < obs n w.2.1})).symm
  rw [he]
  exact isOpen_iUnion fun n => isOpen_lt
    ((obs_continuous n).comp (continuous_fst.comp continuous_fst))
    ((obs_continuous n).comp (continuous_fst.comp continuous_snd))

/-- Reuse the exact invariant finite rotations from the compact obstruction:
the order alone is open and has increasing self-couplings up to a
discarded mass tending to zero. The ambient open set is chosen in the
original topology and the law is diffuse. -/
theorem cantor_open_increasing_approximants (j : Tape → X) (hj : Continuous j) (hi : Injective j) :
    ∃ (B : Set X) (U : Set (X × X)) (η : ProbabilityMeasure X)
      (f : ℕ → X → ℝ) (p : ℕ → CompactQuotaLaw η η),
      IsCompact B ∧ B ⊆ range j ∧ IsOpen U ∧ NullSingletonClass (η : Measure X) ∧
      (η : Measure X) B = 1 ∧
      (∀ n, Measurable (f n)) ∧ (∀ n x, |f n x| ≤ (2 : ℝ)^n) ∧
      (∀ z ∈ U ∩ (B ×ˢ B), (∀ n, f n z.1 ≤ f n z.2) ∧ ∃ n, f n z.1 < f n z.2) ∧
      Tendsto (fun n => (p n).measure.real (U ∩ (B ×ˢ B))ᶜ) atTop (𝓝 0) := by
  obtain ⟨s,hs⟩ := exists_common_rotation_law
  let J : D → X := j ∘ interleave
  have hJ := hj.comp interleave_cont
  have hJi := hi.comp interleave_inj
  let K := Prod.map J J
  have hK : Continuous K := hJ.prodMap hJ
  have hKi : Injective K := fun z w h =>
    Prod.ext (hJi (congrArg Prod.fst h)) (hJi (congrArg Prod.snd h))
  obtain ⟨U,hU,hpre⟩ := (hK.isClosedEmbedding hKi).isEmbedding.isInducing.isOpen_iff.mp rankIncrease_open
  let B := range J
  let η := s.map J
  have hB : IsCompact B := isCompact_range hJ
  let emb : MeasurableEmbedding J := (hJ.isClosedEmbedding hJi).measurableEmbedding
  let f (n : ℕ) (x : X) := obs n ((emb.invFun x).1)
  let p (n : ℕ) := graphCoupling s J hJ.measurable n (hs n)
  have hη : (η : Measure X) B = 1 := by
    change ((s : Measure D).map J) B = 1
    have he : J ⁻¹' B = univ := eq_univ_of_forall fun z => mem_range_self z
    rw [Measure.map_apply (show Measurable J from hJ.measurable) hB.isClosed.measurableSet,he,measure_univ]
  refine ⟨B,U,η,f,p,hB,?_,hU,ambient_atomless s (rotation_law_atomless s hs) J hJ.measurable hJi,
    hη,?_,fun n x => obs_bound n _,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact ⟨interleave z,rfl⟩
  · exact fun n => (obs_measurable n).comp (measurable_fst.comp emb.measurable_invFun)
  · rintro ⟨x,y⟩ ⟨hu,hx,hy⟩
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    have H : (a,b) ∈ rankIncrease := by
      rw [← hpre]
      exact hu
    obtain ⟨k,hk⟩ := H
    change obs k a.1 < obs k b.1 at hk
    change (∀ n, f n (J a) ≤ f n (J b)) ∧ ∃ n, f n (J a) < f n (J b)
    simp only [f,emb.leftInverse_invFun.eq]
    exact ⟨obs_all_of_one hk,k,hk⟩
  · apply squeeze_zero (fun _ => measureReal_nonneg) _ invpow_tendsto
    intro n
    let A (z : D) := (J z,J (T n z))
    have hm : Measurable A := hJ.measurable.prodMk (hJ.measurable.comp (T_cont n).measurable)
    have hG : MeasurableSet (U ∩ (B ×ˢ B)) :=
      hU.measurableSet.inter (hB.isClosed.measurableSet.prod hB.isClosed.measurableSet)
    change ((s : Measure D).map A).real (U ∩ (B ×ˢ B))ᶜ ≤ _
    rw [measureReal_def,Measure.map_apply hm hG.compl,← measureReal_def,← wrap_mass s n (hs n)]
    refine measureReal_mono (fun z hz => ?_) (measure_ne_top _ _)
    by_contra h
    have hr : (z,T n z) ∈ rankIncrease := ⟨n,(nonwrap_increases n z h).2⟩
    rw [← hpre] at hr
    exact hz ⟨hr,mem_range_self z,mem_range_self (T n z)⟩

end OpenRankCarrier
