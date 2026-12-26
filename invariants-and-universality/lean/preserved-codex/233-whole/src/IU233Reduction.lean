import IU233Statement

/-! No almost-full source class in the reduction case. The two-point chart
uses the original factors. It gives Borelness only when the original
observation reflects equivalence. -/
open Set Function Filter MeasureTheory
open InvariantsUniversality.PrimeExtension
open scoped Classical
namespace InvariantsUniversality.Resampling.Collision

universe u v

variable {X : ℕ → Type u} {I K : BitIdeal ℕ} {Γ : RankClass} {α : Ordinal.{0}}

theorem realization_not_one {L : Filter (Bank X)} {P : Filter (Pair X)}
    (fst : Tendsto Prod.fst P L) (snd : Tendsto Prod.snd P L)
    {b : Bank X → Cantor} (j : J P b K.Rel = K.sets) (proper : K.Proper) :
    ¬ OneClass L b K.Rel := by
  rintro ⟨z,hz⟩
  apply proper
  rw [← j]
  change ∀ᶠ p in P, K.Rel (b p.1) (b (splice univ p.1 p.2))
  filter_upwards [fst.eventually hz, snd.eventually hz] with p hp hq
  rw [splice_univ]
  exact K.rel_trans (K.rel_symm hp) hq

variable [∀ i, MeasurableSpace (X i)]

theorem separated_nontrivial (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (sep : Separated μ) (i : ℕ) : Nontrivial (X i) := by
  obtain ⟨δ,pos,h⟩ := sep
  obtain ⟨D,_,lo,hi⟩ := h i
  have hd : D.Nonempty := by
    by_contra! e
    rw [e,measureReal_empty] at lo
    exact (not_lt.mpr lo) pos
  have hc : Dᶜ.Nonempty := by
    by_contra! e
    have eu : D = univ := by simpa using congrArg (fun A : Set (X i) => Aᶜ) e
    rw [eu,probReal_univ] at hi
    exact (not_lt.mpr hi) (sub_lt_self 1 pos)
  obtain ⟨a,ha⟩ := hd
  obtain ⟨b,hb⟩ := hc
  exact ⟨a,b,fun e => hb (e ▸ ha)⟩

namespace Trial
variable (d : Trial.{u,v} X I Γ α)

theorem source_borel [∀ i, Nontrivial (X i)] (red : d.Reduces) : I.Borel := by
  choose a b ne using fun i => exists_pair_ne (X i)
  let chart (s : Cantor) (i : ℕ) := if s i = true then b i else a i
  have mc : Measurable chart := by
    apply measurable_pi_iff.mpr
    intro i
    exact (measurable_of_countable (fun t : Bool => if t = true then b i else a i)).comp
      (measurable_pi_apply i)
  have eq : I.codes = (fun s : Cantor => (d.f a,d.f (chart s))) ⁻¹'
      {p : d.Y × d.Y | d.R p.1 p.2} := by
    ext s
    have diff : bitsSupport s = {i | a i ≠ chart s i} := by
      ext i
      cases e : s i <;> simp [bitsSupport,chart,e,ne i]
    change bitsSupport s ∈ I.sets ↔ d.R (d.f a) (d.f (chart s))
    rw [diff]
    exact ⟨d.obs a _,red a _⟩
  change MeasurableSet I.codes
  rw [eq]
  exact d.borelR.preimage (measurable_const.prodMk (d.mf.comp mc))

theorem transfer {L : Filter (Bank X)} [L.NeBot] (red : d.Reduces)
    (one : OneClass L d.f d.R) {b : Bank X → Cantor} (obs : Observes I b I.Rel) :
    OneClass L b I.Rel := by
  obtain ⟨z,hz⟩ := one
  obtain ⟨a,ha⟩ := hz.exists
  exact ⟨b a,hz.mono fun x hx => obs a x (red a x (d.equivR.trans (d.equivR.symm ha) hx))⟩

variable [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)] [∀ i, BorelSpace (X i)]

theorem category_exclusion [∀ i, Nontrivial (X i)] (proper : I.Proper)
    (fin : I.ContainsFinite) (red : d.Reduces) : ¬ OneClass (residual (Bank X)) d.f d.R := by
  have : (residual (Bank X)).NeBot :=
    ⟨fun h => (dense_of_mem_residual (empty_mem_iff_bot.mpr h)).nonempty.ne_empty rfl⟩
  obtain ⟨β,_,_,hr⟩ := PrimeSigma.allBorel (show MeasurableSet I.codes from d.source_borel red)
  obtain ⟨_,_,b,_,obs,j⟩ := category_converse (Γ := .sigma) (α := β) (K := I)
    X fin Subset.rfl hr
  intro one
  exact realization_not_one (tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst)
    (tendsto_residual_of_isOpenMap continuous_snd isOpenMap_snd) j proper
      (d.transfer red one obs)

omit [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)] [∀ i, BorelSpace (X i)] in
theorem probability_exclusion (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (sep : Separated μ) (proper : I.Proper) (red : d.Reduces) :
    ¬ OneClass (ae (Measure.infinitePi μ)) d.f d.R := by
  have : ∀ i, Nontrivial (X i) := separated_nontrivial μ sep
  obtain ⟨β,_,_,hr⟩ := PrimeSigma.allBorel (show MeasurableSet I.codes from d.source_borel red)
  obtain ⟨_,_,b,_,obs,j⟩ := probability_converse (Γ := .sigma) (α := β) (I := I) (K := I)
    μ sep Subset.rfl hr
  intro one
  exact realization_not_one (measure_tendsto measurePreserving_fst)
    (measure_tendsto measurePreserving_snd) j proper (d.transfer red one obs)

end Trial
end InvariantsUniversality.Resampling.Collision
