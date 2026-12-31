import KW53.Fields

/-! Randomizing one whole row preserves an unordered list, even if its enumeration changes. -/
open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.JPCube
open InvariantsUniversality.Chapter8.ClassHitTests
open scoped ENNReal

namespace InvariantsUniversality.KechrisWolman

/-- A single binary tape indexed by pairs. -/
def rows (z : Cantor) : Rows := fun i j => z (Nat.pair i j)

theorem rows_continuous : Continuous rows :=
  continuous_pi fun i => continuous_pi fun j => continuous_apply (Nat.pair i j)

def mask (n : ℕ) (r : Cantor) : Cantor :=
  fun i => if i.unpair.1 = n then r i.unpair.2 else false

theorem mask_continuous (n : ℕ) : Continuous (mask n) := by
  apply continuous_pi
  intro i
  by_cases h : i.unpair.1 = n
  · simpa only [mask, h, ite_true] using (continuous_apply i.unpair.2 :
      Continuous (fun r : Cantor => r i.unpair.2))
  · simpa only [mask, ite_eq_right h] using
      (continuous_const : Continuous (fun _ : Cantor => false))

def shift (n : ℕ) (z r : Cantor) := rawXor (mask n r) z

theorem shift_continuous (n : ℕ) : Continuous (fun p : Cantor × Cantor => shift n p.1 p.2) :=
  rawXor_cont.comp (((mask_continuous n).comp continuous_snd).prodMk continuous_fst)

theorem shift_E1 (n : ℕ) (z r : Cantor) : E1 (rows (shift n z r)) (rows z) := by
  refine ⟨n+1, fun i hi => ?_⟩
  funext j
  have h : i ≠ n := by omega
  simp [rows,mask,shift,rawXor,h]

theorem shift_sum (n : ℕ) (z r y : Cantor) :
    rawXor (rows (shift n z r) n) y = rawXor (rawXor (rows z n) y) r := by
  funext j
  simp only [rows,shift,rawXor,mask,Nat.unpair_pair,ite_true]
  have assoc : ∀ a b c : Bool,
      (if (if a then !b else b) then !c else c) =
      (if (if b then !c else c) then !a else a) := by decide
  exact assoc (r j) (z (Nat.pair n j)) (y j)

/-- Fubini and Kuratowski–Ulam each let us swap these Borel sections. -/
private theorem typical_sum (L : Filter Cantor) [L.NeBot] [CountableInterFilter L]
    (translate : ∀ a, Tendsto (rawXor a) L L)
    (exchange : ∀ A : Set (Cantor × Cantor), MeasurableSet A →
      (∀ᶠ z in L, ∀ᶠ r in L, (z,r) ∈ A) → ∀ᶠ r in L, ∀ᶠ z in L, (z,r) ∈ A)
    {D : Set Cantor} (hd : MeasurableSet D) (hL : D ∈ L)
    {f : Rows → ℕ → Cantor} (hf : Measurable f) (hi : InvariantList f) :
    ∀ᶠ z in L, ∀ n i, rawXor (rows z n) (f (rows z) i) ∈ D := by
  refine eventually_countable_forall.mpr fun n => ?_
  let G : Set Cantor := {z | ∀ i, rawXor (rows z n) (f (rows z) i) ∈ D}
  have mg : MeasurableSet G := by
    unfold G
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    have pair : Measurable (fun z : Cantor => (rows z n, f (rows z) i)) :=
      ((measurable_pi_apply n).comp rows_continuous.measurable).prodMk
        ((measurable_pi_apply i).comp (hf.comp rows_continuous.measurable))
    exact hd.preimage (rawXor_cont.measurable.comp pair)
  let A : Set (Cantor × Cantor) := {p | shift n p.1 p.2 ∈ G}
  have ma : MeasurableSet A := mg.preimage (shift_continuous n).measurable
  have left : ∀ᶠ z in L, ∀ᶠ r in L, (z,r) ∈ A := by
    refine Eventually.of_forall fun z => ?_
    have all : ∀ᶠ r in L, ∀ i, rawXor (rawXor (rows z n) (f (rows z) i)) r ∈ D :=
      eventually_countable_forall.mpr fun i => translate _ hL
    refine all.mono fun r hr i => ?_
    have listed : f (rows (shift n z r)) i ∈ range (f (rows z)) := by
      rw [← hi _ _ (shift_E1 n z r)]
      exact mem_range_self i
    obtain ⟨j,hj⟩ := listed
    change rawXor (rows (shift n z r) n) (f (rows (shift n z r)) i) ∈ D
    rw [shift_sum, ← hj]
    exact hr j
  obtain ⟨r,hr⟩ := (exchange A ma left).exists
  have moved : ∀ᶠ z in L, rawXor (mask n r) z ∈ G := hr
  have twice := (translate (mask n r)).eventually moved
  change ∀ᶠ z in L, z ∈ G
  exact twice.mono fun z hz => by rwa [rawXor_add_cancel] at hz

/-- Simultaneously for all rows and all outputs of the list. -/
theorem list_ae_avoids {B : Set Cantor} (hb : MeasurableSet B) (hn : fairHaar B = 0)
    {f : Rows → ℕ → Cantor} (hf : Measurable f) (hi : InvariantList f) :
    ∀ᶠ z in ae fairHaar, ∀ n i, rawXor (rows z n) (f (rows z) i) ∈ (core B)ᶜ := by
  refine typical_sum (ae fairHaar) xor_ae ?_ (core_borel hb).compl
    (null_compl_ae (core_null hn)) hf hi
  intro A ma
  exact (Measure.ae_ae_comm (μ := fairHaar) (ν := fairHaar)
    (p := fun z r => (z,r) ∈ A) ma).mp

theorem residual_neBot : (residual Cantor).NeBot := by
  refine ⟨fun h => ?_⟩
  have e : (∅ : Set Cantor) ∈ residual Cantor := by rw [h]; exact mem_bot
  exact not_isMeagre_of_mem_residual e IsMeagre.empty

theorem list_residual_hits {B : Set Cantor} (hb : MeasurableSet B) (hr : B ∈ residual Cantor)
    {f : Rows → ℕ → Cantor} (hf : Measurable f) (hi : InvariantList f) :
    ∀ᶠ z in residual Cantor, ∀ n i, rawXor (rows z n) (f (rows z) i) ∈ core B := by
  let := residual_neBot
  exact typical_sum (residual Cantor) xor_residual
    (fun _ ma => ma.baireMeasurableSet.eventually_eventually_swap.mp)
    (core_borel hb) (core_residual hr) hf hi

end InvariantsUniversality.KechrisWolman

