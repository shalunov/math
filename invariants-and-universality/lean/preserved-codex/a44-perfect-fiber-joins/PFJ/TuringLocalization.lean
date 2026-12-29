import PFJ.Localization
import PFJ.Positive

/-!
# Common computations from dependent samples

The measurable enumeration below ranges exactly over each lower cone. Unfinished
programs can cause repetitions, but can never introduce an extraneous output.
Combining this enumeration with the positive-probability lemma and the product
coupling argument gives the independent-copy localization lemma for actual
oracle computations. The address-removal lemma uses only independence of the
private fair tape from the pair of remaining observations.
-/

open Martin Martin.Computability MeasureTheory ProbabilityTheory Set
open scoped Classical

namespace PFJ.TuringLocalization

noncomputable section

/-- A Borel candidate which agrees with every successfully computed tape. -/
def candidate (e : OracleCode) (y : Oracle) : Oracle :=
  fun n ↦ if 1 ∈ OracleCode.eval (oracleFunction y) e n then true else false

theorem candidate_measurable (e : OracleCode) : Measurable (candidate e) :=
  measurable_pi_iff.mpr fun n ↦ Measurable.ite
    (OracleCode.halting_set_open e n 1).measurableSet measurable_const measurable_const

/-- Filter the candidates through the actual Borel reduction relation so
that every listed tape really lies in the lower cone. -/
def output (e : OracleCode) (y : Oracle) : Oracle :=
  if Reduces (candidate e y) y then candidate e y else zeroOracle

theorem output_measurable (e : OracleCode) : Measurable (output e) :=
  Measurable.ite (reduces_measurable _ _ (candidate_measurable e) measurable_id)
    (candidate_measurable e) measurable_const

theorem output_reduces (e : OracleCode) (y : Oracle) : Reduces (output e y) y := by
  unfold output
  split
  · assumption
  · exact zeroOracle_reduces _

theorem output_covers {x y : Oracle} (h : Reduces x y) : ∃ e, output e y = x := by
  obtain ⟨e, he⟩ := (OracleCode.turingReducible_iff_exists_code _ _).mp h
  have hc : candidate e y = x := by
    funext n
    cases hx : x n <;> simp [candidate, he, oracleFunction, hx]
  exact ⟨e, by simp [output, hc, h]⟩

/-- A fresh fair tape almost surely cannot compute a specified real outside
the base's lower cone. -/
theorem fair_null {z w : Oracle} (hw : ¬Reduces w z) :
    fairCoin {r | Reduces w (join z r)} = 0 :=
  by_contra fun hn ↦ hw (PFJ.Positive.positive_probability z w hn)

/-- Only the left marginal needs an effective sampler relative to the base.
No uniform index or effective rate of convergence is required. -/
theorem sampled_null {z w : Oracle} (hw : ¬Reduces w z)
    {μ : MeasureTheory.Measure Oracle} {G : Oracle → Oracle}
    (hG : MeasurePreserving G fairCoin μ)
    (hGred : ∀ᵐ r ∂fairCoin, Reduces (G r) (join z r)) :
    μ {d | Reduces w (join z d)} = 0 := by
  have hm : MeasurableSet {d | Reduces w (join z d)} :=
    reduces_measurable _ _ measurable_const (measurable_join measurable_const measurable_id)
  rw [← hG.measure_preimage hm.nullMeasurableSet]
  refine measure_mono_null_ae ?_ (fair_null hw)
  filter_upwards [hGred] with r hr h
  exact reduces_trans h (join_reduces (reduces_join_left _ _) hr)

section Product

variable {ι : Type*} {Ω A B : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSpace (B i)] [∀ i, Countable (A i)]
    {κ : ∀ i, MeasureTheory.Measure (Ω i)} [∀ i, IsProbabilityMeasure (κ i)]
    {μ : ∀ i, MeasureTheory.Measure (A i × B i)} [∀ i, IsProbabilityMeasure (μ i)]
    {L : ∀ i, Bool → Ω i → A i} {R : ∀ i, Ω i → B i}

/-- Section 2, localization by independent copies. The output real may
depend on both observations. The conclusion holds simultaneously for every
real computed by both of them. -/
theorem ae_common
    (hpair : ∀ i b, MeasurePreserving (fun u ↦ (L i b u, R i u)) (κ i) (μ i))
    (hi : ∀ i, IndepFun (L i false) (L i true) (κ i))
    {D : (∀ i, A i) → Oracle} {E : (∀ i, B i) → Oracle}
    (hD : Measurable D) (hE : Measurable E) (z z' : Oracle)
    {G : Oracle → Oracle}
    (hG : MeasurePreserving G fairCoin
      ((MeasureTheory.Measure.infinitePi μ).map fun x ↦ D (fun i ↦ (x i).1)))
    (hGred : ∀ᵐ r ∂fairCoin, Reduces (G r) (join z r)) :
    ∀ᵐ x ∂MeasureTheory.Measure.infinitePi μ, ∀ w,
      Reduces w (join z (D (fun i ↦ (x i).1))) →
      Reduces w (join z' (E (fun i ↦ (x i).2))) → Reduces w z := by
  let U := fun e a ↦ output e (join z (D a))
  let V := fun e b ↦ output e (join z' (E b))
  have hU (e : OracleCode) : Measurable (U e) :=
    (output_measurable e).comp (measurable_join measurable_const hD)
  have hV (e : OracleCode) : Measurable (V e) :=
    (output_measurable e).comp (measurable_join measurable_const hE)
  have hb : MeasurableSet {w | ¬Reduces w z} :=
    (reduces_measurable _ _ measurable_id measurable_const).compl
  have hatom (e : OracleCode) (w : Oracle) (hw : ¬Reduces w z) :
      MeasureTheory.Measure.infinitePi μ {x | U e (fun i ↦ (x i).1) = w} = 0 := by
    have h0 := sampled_null hw hG hGred
    have hm : Measurable (fun (x : ∀ i, A i × B i) ↦ D (fun i ↦ (x i).1)) := by fun_prop
    have hs : MeasurableSet {d | Reduces w (join z d)} :=
      reduces_measurable _ _ measurable_const (measurable_join measurable_const measurable_id)
    rw [MeasureTheory.Measure.map_apply hm hs] at h0
    refine measure_mono_null ?_ h0
    intro x hx
    change U e (fun i ↦ (x i).1) = w at hx
    subst w
    exact output_reduces _ _
  filter_upwards [PFJ.Localization.ae_localization hpair hi hU hV hb hatom] with x hx
  intro w hw hv
  obtain ⟨e, he⟩ := output_covers hw
  obtain ⟨f, hf⟩ := output_covers hv
  by_contra hbad
  apply hx e f (he.trans hf.symm)
  change ¬Reduces (output e (join z (D (fun i ↦ (x i).1)))) z
  rw [he]
  exact hbad

end Product

section Address

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Borelness of the actual universal lower-bound condition. -/
theorem measurable_common {U V Z : Ω → Oracle}
    (hU : Measurable U) (hV : Measurable V) (hZ : Measurable Z) :
    MeasurableSet {x | ∀ w, Reduces w (U x) → Reduces w (V x) → Reduces w (Z x)} := by
  let W := fun e x ↦ output e (V x)
  have hm (e : OracleCode) : Measurable (W e) := (output_measurable e).comp hV
  have h : {x | ∀ w, Reduces w (U x) → Reduces w (V x) → Reduces w (Z x)} =
      ⋂ e, ({x | Reduces (W e x) (U x)}ᶜ ∪ {x | Reduces (W e x) (Z x)}) := by
    ext x
    rw [mem_iInter]
    constructor
    · intro hx e
      by_cases h : Reduces (W e x) (U x)
      · exact Or.inr (hx _ h (output_reduces e (V x)))
      · exact Or.inl h
    · intro hx w hu hv
      obtain ⟨e, he⟩ := output_covers hv
      have hi : ¬Reduces (output e (V x)) (U x) ∨ Reduces (output e (V x)) (Z x) := hx e
      rw [he] at hi
      exact hi.resolve_left (not_not.mpr hu)
  rw [h]
  exact MeasurableSet.iInter fun e ↦
    (reduces_measurable _ _ (hm e) hU).compl.union (reduces_measurable _ _ (hm e) hZ)

/-- Conditional form with a fixed base and a fixed opposite observation. -/
theorem remove_address_fixed (z w : Oracle) :
    ∀ᵐ r ∂fairCoin, ∀ u, Reduces u (join z r) → Reduces u w → Reduces u z := by
  have he : ∀ᵐ r ∂fairCoin, ∀ e, Reduces (output e w) (join z r) → Reduces (output e w) z := by
    refine ae_all_iff.mpr fun e ↦ ?_
    by_cases h : Reduces (output e w) z
    · exact Filter.Eventually.of_forall fun _ _ ↦ h
    · have hn : ∀ᵐ r ∂fairCoin, ¬Reduces (output e w) (join z r) := by
        rw [ae_iff]
        simp only [not_not]
        exact fair_null h
      exact hn.mono fun _ hr h' ↦ (hr h').elim
  filter_upwards [he] with r hr
  intro u hu huw
  obtain ⟨e, rfl⟩ := output_covers huw
  exact hr e hu

/-- The opposite observation and the base can be arbitrarily dependent. -/
theorem remove_address_prod {P : MeasureTheory.Measure Ω}
    {Z W : Ω → Oracle} (hZ : Measurable Z) (hW : Measurable W) :
    ∀ᵐ p ∂P.prod fairCoin, ∀ u,
      Reduces u (join (Z p.1) p.2) → Reduces u (W p.1) → Reduces u (Z p.1) := by
  refine (MeasureTheory.Measure.ae_prod_iff_ae_ae (measurable_common
    (measurable_join (hZ.comp measurable_fst) measurable_snd) (hW.comp measurable_fst)
    (hZ.comp measurable_fst))).mpr ?_
  exact Filter.Eventually.of_forall fun x ↦ remove_address_fixed (Z x) (W x)

/-- Section 2, removing the entire private fair tape. The required
independence is from the ordered pair, jointly. -/
theorem remove_address {P : MeasureTheory.Measure Ω} [IsProbabilityMeasure P]
    {Z W R : Ω → Oracle} (hZ : Measurable Z) (hW : Measurable W)
    (hR : MeasurePreserving R P fairCoin)
    (hi : IndepFun (fun x ↦ (Z x, W x)) R P) :
    ∀ᵐ x ∂P, ∀ u, Reduces u (join (Z x) (R x)) → Reduces u (W x) → Reduces u (Z x) := by
  have hp : MeasurePreserving (fun x ↦ ((Z x, W x), R x)) P
      ((P.map fun x ↦ (Z x, W x)).prod fairCoin) := by
    refine ⟨(hZ.prodMk hW).prodMk hR.measurable, ?_⟩
    rw [hi.map_prod_eq_prod_map_map (hZ.prodMk hW).aemeasurable hR.measurable.aemeasurable,
      hR.map_eq]
  exact hp.quasiMeasurePreserving.ae (remove_address_prod measurable_fst measurable_snd)

end Address

section FiniteTails

/-- Attach any fixed finite prefix to an oracle. -/
def prepend : List Bool → Oracle → Oracle
  | [], r => r
  | b :: p, r => fun n ↦ if n = 0 then b else prepend p r (n-1)

lemma prepend_measurable (p : List Bool) : Measurable (prepend p) := by
  induction p with
  | nil => exact measurable_id
  | cons b p ih =>
    refine measurable_pi_iff.mpr fun n ↦ ?_
    cases n
    · exact measurable_const
    · exact (measurable_pi_apply _).comp ih

lemma prepend_reduces (p : List Bool) (r : Oracle) : Reduces (prepend p r) r := by
  induction p with
  | nil => exact reduces_refl _
  | cons b p ih =>
    refine (reduces_iff_recursiveIn _ _).mpr ?_
    have hbit := (reduces_iff_recursiveIn _ _).mp ih
    have ht := total_comp (f := fun i ↦ bit (prepend p r i)) hbit
      (total_primrec (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))
    have he := Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0))
      (Primrec.const (bit b)) (Primrec.snd.comp Primrec.unpair)
    refine (total_comp (total_primrec he) (total_pair (total_primrec Primrec.id) ht)).of_eq ?_
    intro n
    cases n <;> simp [oracleFunction, prepend]

variable {I : Type*}

/-- Read one independent column per address from a fresh fair source. -/
def columns (p : I ↪ ℕ) (r : Oracle) (i : I) : Oracle := fun n ↦ r (Nat.pair (p i) n)

theorem columns_law (p : I ↪ ℕ) :
    MeasurePreserving (columns p) fairCoin
      (MeasureTheory.Measure.infinitePi (fun _ : I ↦ fairCoin)) := by
  let h : I × ℕ → ℕ := fun j ↦ Nat.pair (p j.1) j.2
  have hi : Function.Injective h := by
    rintro ⟨i,n⟩ ⟨j,m⟩ he
    have he' := congrArg Nat.unpair he
    simp [h] at he'
    exact Prod.ext he'.1 he'.2
  have h₁ : MeasurePreserving (fun r : Oracle ↦ fun i ↦ r (h i)) fairCoin
      (coinMeasure (I × ℕ)) :=
    ⟨by fun_prop, MeasureTheory.Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℕ ↦ fairBit) hi⟩
  have h₂ : MeasurePreserving (MeasurableEquiv.curry I ℕ Bool) (coinMeasure (I × ℕ))
      (MeasureTheory.Measure.infinitePi (fun _ : I ↦ fairCoin)) :=
    ⟨by fun_prop, MeasureTheory.Measure.infinitePi_map_curry (fun _ _ ↦ fairBit)⟩
  exact h₂.comp h₁

theorem column_reduces (p : I ↪ ℕ) (r : Oracle) (i : I) : Reduces (columns p r i) r := by
  have h := (reduces_iff_recursiveIn r r).mp (reduces_refl r)
  exact (reduces_iff_recursiveIn _ _).mpr (total_comp (f := fun k ↦ bit (r k)) h
    (total_primrec (Primrec₂.natPair.comp (Primrec.const (p i)) Primrec.id)))

/-- Any finite sequence of the indexed tapes, with its fixed prefixes.
The empty sequence contributes only a computable tape. -/
def bundle (q : I → List Bool) (r : I → Oracle) : List I → Oracle
  | [] => zeroOracle
  | i :: l => join (prepend (q i) (r i)) (bundle q r l)

theorem bundle_measurable (q : I → List Bool) (l : List I) :
    Measurable (fun r ↦ bundle q r l) := by
  induction l with
  | nil => exact measurable_const
  | cons i l ih =>
    exact measurable_join ((prepend_measurable (q i)).comp (measurable_pi_apply i)) ih

theorem bundle_reduces (p : I ↪ ℕ) (q : I → List Bool) (r : Oracle) (l : List I) :
    Reduces (bundle q (columns p r) l) r := by
  induction l with
  | nil => exact zeroOracle_reduces _
  | cons i l ih =>
    exact join_reduces (reduces_trans (prepend_reduces _ _) (column_reduces p r i)) ih

/-- Address removal for any finite list of independent tails, with arbitrary
fixed finite prefixes. The source need not be effectively reindexed. -/
theorem remove_finite_addresses [Countable I] {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [IsProbabilityMeasure P]
    {Z W : Ω → Oracle} {R : Ω → I → Oracle}
    (hZ : Measurable Z) (hW : Measurable W)
    (hR : MeasurePreserving R P (MeasureTheory.Measure.infinitePi fun _ ↦ fairCoin))
    (hi : IndepFun (fun x ↦ (Z x, W x)) R P) (q : I → List Bool) (l : List I) :
    ∀ᵐ x ∂P, ∀ u, Reduces u (join (Z x) (bundle q (R x) l)) →
      Reduces u (W x) → Reduces u (Z x) := by
  obtain ⟨p⟩ := nonempty_embedding_nat I
  let B := fun r ↦ bundle q r l
  have hB : Measurable B := bundle_measurable q l
  let ν := MeasureTheory.Measure.infinitePi (fun _ : I ↦ fairCoin)
  have hp : MeasurePreserving (fun x ↦ ((Z x, W x), R x)) P
      ((P.map fun x ↦ (Z x, W x)).prod ν) := by
    refine ⟨(hZ.prodMk hW).prodMk hR.measurable, ?_⟩
    rw [hi.map_prod_eq_prod_map_map (hZ.prodMk hW).aemeasurable hR.measurable.aemeasurable,
      hR.map_eq]
  have hae (z w : Oracle) : ∀ᵐ r ∂ν, ∀ u,
      Reduces u (join z (B r)) → Reduces u w → Reduces u z := by
    have hm := measurable_common (measurable_join (measurable_const (a := z)) hB)
      (measurable_const (a := w)) (measurable_const (a := z))
    change ∀ᵐ r ∂MeasureTheory.Measure.infinitePi (fun _ : I ↦ fairCoin), _
    rw [← (columns_law p).map_eq, ae_map_iff (columns_law p).measurable.aemeasurable hm]
    filter_upwards [remove_address_fixed z w] with r hr
    exact fun u hu ↦ hr u (reduces_trans hu (join_mono (reduces_refl _) (bundle_reduces _ _ _ _)))
  let H (x : (Oracle × Oracle) × (I → Oracle)) :=
    ∀ u, Reduces u (join x.1.1 (B x.2)) → Reduces u x.1.2 → Reduces u x.1.1
  have hm : MeasurableSet {x | H x} :=
    measurable_common (measurable_join measurable_fst.fst (hB.comp measurable_snd))
      measurable_fst.snd measurable_fst.fst
  exact hp.quasiMeasurePreserving.ae ((MeasureTheory.Measure.ae_prod_iff_ae_ae hm).mpr
    (Filter.Eventually.of_forall fun x ↦ hae x.1 x.2))

end FiniteTails

end

end PFJ.TuringLocalization
