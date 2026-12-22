module

public import AnalyticHull
public import Mathlib.Data.Nat.Pairing

@[expose] public section

open Set Function MeasureTheory
open scoped Topology

set_option linter.style.haveILetI false

namespace InvariantsUniversality.HKLColoring

abbrev Cantor := ℕ → Bool

def Smooth {X : Type*} [MeasurableSpace X] (E : Setoid X) : Prop :=
  ∃ f : X → Cantor, Measurable f ∧ ∀ x y, f x = f y ↔ E x y

def LocalColoring {X : Type*} [MeasurableSpace X] (E F : Setoid X) : Prop :=
  ∃ c : X → ℕ, Measurable c ∧ ∀ x y, F x y → ¬ E x y → c x ≠ c y

/-- The smooth-intersection step needed also at limit stages of Miller's
derivative. Every constituent classifier is proved Borel, not a raw map. -/
theorem measurable_classifier_countable_intersection {X : Type*} [MeasurableSpace X]
    (F : ℕ → Setoid X) (hF : ∀ n, Smooth (F n)) :
    ∃ f : X → Cantor, Measurable f ∧ ∀ x y, f x = f y ↔ ∀ n, F n x y := by
  classical
  choose f hf hsep using hF
  let c (x : X) (k : ℕ) : Bool := f (Nat.unpair k).1 x (Nat.unpair k).2
  refine ⟨c,measurable_pi_iff.mpr (fun k => (measurable_pi_apply _).comp (hf _)),
    fun x y => ?_⟩
  constructor
  · intro h n
    apply (hsep n x y).mp
    funext k
    simpa [c] using congrFun h (Nat.pair n k)
  · intro h
    funext k
    exact congrFun ((hsep _ x y).mpr (h _)) _

private def interleave (a b : Cantor) : Cantor :=
  fun n => if n % 2 = 0 then a (n/2) else b (n/2)

private theorem interleave_even (a b : Cantor) (n : ℕ) : interleave a b (2*n) = a n := by
  have hd : (2*n)/2 = n := by omega
  have hm : (2*n)%2 = 0 := by omega
  simp [interleave,hd,hm]

private theorem interleave_odd (a b : Cantor) (n : ℕ) : interleave a b (2*n+1) = b n := by
  have hd : (2*n+1)/2 = n := by omega
  simp [interleave,hd]

private theorem measurable_interleave {X : Type*} [MeasurableSpace X]
    {a b : X → Cantor} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => interleave (a x) (b x)) := by
  apply measurable_pi_iff.mpr
  intro k
  by_cases hk : k % 2 = 0
  · simpa [interleave,hk,Function.comp_def] using (measurable_pi_apply (k/2)).comp ha
  · simpa [interleave,hk,Function.comp_def] using (measurable_pi_apply (k/2)).comp hb

/-- Miller Lecture III, Theorem 13, coloring arm. A local countable Borel
coloring of F minus E supplies a complete Borel E-invariant, not just a
color value at the current representative. -/
theorem smooth_of_local_coloring {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    {E F : Setoid X} (hEF : E ≤ F) (hE : AnalyticSet (graphOf E))
    (hnE : AnalyticSet (graphOf E)ᶜ) (hF : Smooth F) (hcol : LocalColoring E F) :
    Smooth E := by
  classical
  obtain ⟨f,hf,hF⟩ := hF
  obtain ⟨c,hc,hcsep⟩ := hcol
  have hX : AnalyticSet (univ : Set X) := analytic_univ_of_analytic_equivalence hE
  have hFG : MeasurableSet (graphOf F) := by
    have hh : graphOf F = {p : X × X | f p.1 = f p.2} := by
      ext p
      exact (hF p.1 p.2).symm
    rw [hh]
    exact measurableSet_eq_fun (hf.comp measurable_fst) (hf.comp measurable_snd)
  have hFa := analytic_of_product_measurable_on_analytic_space hX hFG
  let A (n : ℕ) : Set X := c ⁻¹' {n}
  have hA (n : ℕ) : AnalyticSet (A n) :=
    analytic_of_measurable_on_analytic_space hX (hc (measurableSet_singleton n))
  have hiA (n : ℕ) : RelIndependent (graphOf F \ graphOf E) (A n) :=
    fun x hx y hy hxy => hcsep x y hxy.1 hxy.2
      ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)
  choose B hAB hB hBi hBinv using fun n =>
    exists_invariant_independent_borel_hull hEF hE hnE hFa (hA n) (hiA n)
  let labels (x : X) (n : ℕ) : Bool := if x ∈ B n then true else false
  have hl : Measurable labels := measurable_pi_iff.mpr
    (fun n => Measurable.ite (hB n) measurable_const measurable_const)
  have hltrue (x : X) (n : ℕ) : labels x n = true ↔ x ∈ B n := by
    by_cases h : x ∈ B n <;> simp [labels,h]
  let out (x : X) := interleave (f x) (labels x)
  refine ⟨out,measurable_interleave hf hl, fun x y => ?_⟩
  constructor
  · intro hh
    have hfxy : f x = f y := funext fun n => by
      simpa only [out,interleave_even] using congrFun hh (2*n)
    have hlxy : labels x = labels y := funext fun n => by
      simpa only [out,interleave_odd] using congrFun hh (2*n+1)
    have hx : x ∈ B (c x) := hAB (c x) (show x ∈ A (c x) from rfl)
    have hy : y ∈ B (c x) := (hltrue y (c x)).mp
      ((congrFun hlxy (c x)).symm.trans ((hltrue x (c x)).mpr hx))
    by_contra hne
    exact hBi (c x) x hx y hy ⟨(hF x y).mp hfxy,hne⟩
  · intro h
    have hfxy := (hF x y).mpr (hEF h)
    have hlxy : labels x = labels y := by
      funext n
      have hxy : x ∈ B n ↔ y ∈ B n :=
        ⟨fun hx => hBinv n x hx y h,fun hy => hBinv n y hy x (E.symm h)⟩
      simp only [labels,hxy]
    simp [out,hfxy,hlxy]

/-- Exact equivalence for the coloring alternative alone. The forward
direction uses the existing smooth relation itself as coarsening. -/
theorem smooth_iff_exists_local_coloring {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    (E : Setoid X) (hE : AnalyticSet (graphOf E)) (hnE : AnalyticSet (graphOf E)ᶜ) :
    Smooth E ↔ ∃ F : Setoid X, E ≤ F ∧ Smooth F ∧ LocalColoring E F := by
  constructor
  · intro hs
    exact ⟨E,le_rfl,hs,fun _ => 0,measurable_const,fun _ _ h hn => (hn h).elim⟩
  · rintro ⟨F,hEF,hF,hcol⟩
    exact smooth_of_local_coloring hEF hE hnE hF hcol

/-- Measurable form for the book's actual Borel subtype of compatible anchors.
This transports the result through its stock Polish upgrade. -/
theorem smooth_iff_exists_local_coloring_standardBorel {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X]
    (E : Setoid X) (hE : MeasurableSet (graphOf E)) :
    Smooth E ↔ ∃ F : Setoid X, E ≤ F ∧ Smooth F ∧ LocalColoring E F := by
  letI := upgradeStandardBorel X
  exact smooth_iff_exists_local_coloring E hE.analyticSet hE.compl.analyticSet

/-- Literal same-anchor comparison of the book. -/
def anchorSetoid {Y P : Type*} (S : Set (Y × P)) (E : Setoid P) : Setoid S where
  r a b := a.val.1 = b.val.1 ∧ E a.val.2 b.val.2
  iseqv := ⟨fun a => ⟨rfl,E.refl a.val.2⟩,fun h => ⟨h.1.symm,E.symm h.2⟩,
    fun h h' => ⟨h.1.trans h'.1,E.trans h.2 h'.2⟩⟩

/-- The verified coloring arm acts on the actual Borel compatible-anchor
domain and yields the exact lookup interface. It does not supply that arm
from separate fiber smoothness. -/
theorem anchor_classifier_of_local_coloring
    {Y P : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace P] [StandardBorelSpace P] {S : Set (Y × P)}
    (hS : MeasurableSet S) {E : Setoid P} (hE : MeasurableSet (graphOf E))
    (hc : ∃ F : Setoid S, anchorSetoid S E ≤ F ∧ Smooth F ∧ LocalColoring (anchorSetoid S E) F) :
    ∃ f : S → Cantor, Measurable f ∧
      ∀ a b : S, a.val.1 = b.val.1 → (f a = f b ↔ E a.val.2 b.val.2) := by
  have := hS.standardBorel
  let a (v : S) : Y := v.val.1
  let p (v : S) : P := v.val.2
  have ha : Measurable a := measurable_fst.comp measurable_subtype_coe
  have hp : Measurable p := measurable_snd.comp measurable_subtype_coe
  have hR : MeasurableSet (graphOf (anchorSetoid S E)) :=
    (measurableSet_eq_fun (ha.comp measurable_fst) (ha.comp measurable_snd)).inter
      (hE.preimage ((hp.comp measurable_fst).prodMk (hp.comp measurable_snd)))
  obtain ⟨f,hf,hs⟩ := (smooth_iff_exists_local_coloring_standardBorel (anchorSetoid S E) hR).mpr hc
  exact ⟨f,hf,fun a b h => (hs a b).trans ⟨And.right,fun he => ⟨h,he⟩⟩⟩

end InvariantsUniversality.HKLColoring

end

