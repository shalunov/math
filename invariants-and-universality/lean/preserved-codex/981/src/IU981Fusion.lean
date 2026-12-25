import IU981Base
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Logic.Encodable.Pi

/-! Theorem 9.8.1, the finer topology, its Baire property and the
zero-one law. The wrapper separates the two topologies on X. -/
namespace InvariantsUniversality.DoubleLarge
noncomputable section
open Set Filter
open scoped Classical Topology

namespace Fine

structure Point where
  val : B

instance : Nonempty Point := ⟨⟨fun _ => 0⟩⟩

/-- Only the first `len` digits of the center enter the stem.
The center also witnesses consistency of the tail requirements. -/
structure Cell where
  center : Point
  len : ℕ
  F : Finset B
  card : F.card ≤ len + 1
  sat : ∀ n ≥ len, ∀ u ∈ F, u n ∈ row center.val n

def Cell.basic (c : Cell) : Set Point :=
  {x | (∀ i < c.len, x.val i = c.center.val i) ∧
       ∀ i ≥ c.len, ∀ u ∈ c.F, u i ∈ row x.val i}

theorem Cell.mem (c : Cell) : c.center ∈ c.basic :=
  ⟨fun _ _ => rfl, c.sat⟩

def stem (x : Point) (l : ℕ) : Cell :=
  ⟨x, l, ∅, by simp, by simp⟩

theorem Cell.refines {c d : Cell} (h : d.center ∈ c.basic)
    (hl : c.len ≤ d.len) (hF : c.F ⊆ d.F) : d.basic ⊆ c.basic := by
  intro x hx
  refine ⟨fun i hi => (hx.1 i (hi.trans_le hl)).trans (h.1 i hi), ?_⟩
  intro n hn u hu
  by_cases hd : n < d.len
  · simpa only [row, hx.1 n hd] using h.2 n hn u hu
  · exact hx.2 n (le_of_not_gt hd) u (hF hu)

theorem common {x : Point} (a b : Cell) (ha : x ∈ a.basic) (hb : x ∈ b.basic) :
    ∃ c : Cell, x ∈ c.basic ∧ c.basic ⊆ a.basic ∩ b.basic := by
  let F := a.F ∪ b.F
  let l := max (max a.len b.len) F.card
  have la : a.len ≤ l := le_trans (le_max_left _ _) (le_max_left _ _)
  have lb : b.len ≤ l := le_trans (le_max_right _ _) (le_max_left _ _)
  have lc : F.card ≤ l := le_max_right _ _
  let c : Cell := ⟨x, l, F, le_trans lc (Nat.le_succ _), by
    intro n hn u hu
    rcases Finset.mem_union.mp hu with h | h
    · exact ha.2 n (la.trans hn) u h
    · exact hb.2 n (lb.trans hn) u h⟩
  exact ⟨c, c.mem, subset_inter
    (Cell.refines (d := c) ha la Finset.subset_union_left)
    (Cell.refines (d := c) hb lb Finset.subset_union_right)⟩

instance : TopologicalSpace Point where
  IsOpen U := ∀ x ∈ U, ∃ c : Cell, x ∈ c.basic ∧ c.basic ⊆ U
  isOpen_univ x _ := ⟨stem x 0, (stem x 0).mem, subset_univ _⟩
  isOpen_inter U V hU hV x hx := by
    obtain ⟨a, ha, haU⟩ := hU x hx.1
    obtain ⟨b, hb, hbV⟩ := hV x hx.2
    obtain ⟨c, hc, h⟩ := common a b ha hb
    exact ⟨c, hc, h.trans (inter_subset_inter haU hbV)⟩
  isOpen_sUnion S hS x hx := by
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
    obtain ⟨c, hc, hcU⟩ := hS U hU x hxU
    exact ⟨c, hc, hcU.trans (subset_sUnion_of_mem hU)⟩

theorem basic_at {U : Set Point} (hU : IsOpen U) {x : Point} (hx : x ∈ U) :
    ∃ c : Cell, x ∈ c.basic ∧ c.basic ⊆ U := hU x hx

theorem Cell.isOpen (c : Cell) : IsOpen c.basic :=
  fun _ hx => ⟨c, hx, Subset.rfl⟩

def Cell.lengthen (c : Cell) (m : ℕ) : Cell :=
  ⟨c.center, max c.len m, c.F, c.card.trans (Nat.succ_le_succ (le_max_left _ _)),
    fun n hn => c.sat n ((le_max_left _ _).trans hn)⟩

theorem Cell.lengthen_sub (c : Cell) (m : ℕ) : (c.lengthen m).basic ⊆ c.basic :=
  Cell.refines (d := c.lengthen m) c.mem (le_max_left _ _) (Finset.Subset.refl _)

/-- Nest basic sets through dense opens. For every row, all sufficiently
late stems specify the same row, and it satisfies every earlier requirement. -/
instance : BaireSpace Point where
  baire_property D hD hd := by
    apply dense_iff_inter_open.mpr
    rintro U hU ⟨x, hx⟩
    obtain ⟨c₀, _, hc₀⟩ := basic_at hU hx
    have step (n : ℕ) (c : Cell) :
        ∃ d : Cell, d.basic ⊆ c.basic ∩ D n ∧ n < d.len := by
      obtain ⟨y, hy⟩ := (hd n).inter_open_nonempty _ c.isOpen ⟨_, c.mem⟩
      obtain ⟨d, _, h⟩ := basic_at (c.isOpen.inter (hD n)) hy
      exact ⟨d.lengthen (n+1), (d.lengthen_sub _).trans h,
        (Nat.lt_succ_self n).trans_le (le_max_right _ _)⟩
    choose nextCell hnext hlen using step
    let c : ℕ → Cell := Nat.rec c₀ nextCell
    have sub : Antitone (fun n => (c n).basic) :=
      antitone_nat_of_succ_le fun n => (hnext n (c n)).trans inter_subset_left
    let y : Point := ⟨fun i => (c (i+1)).center.val i⟩
    have hy (n : ℕ) : y ∈ (c n).basic := by
      have agree (i : ℕ) : ∃ z ∈ (c n).basic, y.val i = z.val i := by
        let m := max n (i+1)
        have hz : (c m).center ∈ (c (i+1)).basic :=
          sub (le_max_right _ _) (c m).mem
        exact ⟨_, sub (le_max_left _ _) (c m).mem, (hz.1 i (hlen i (c i))).symm⟩
      constructor
      · intro i hi
        obtain ⟨z, hz, he⟩ := agree i
        exact he.trans (hz.1 i hi)
      · intro i hi u hu
        obtain ⟨z, hz, he⟩ := agree i
        simpa only [row, he] using hz.2 i hi u hu
    exact ⟨y, hc₀ (hy 0), mem_iInter.mpr fun n => (hnext n (c n) (hy (n+1))).2⟩

/-- Every ordinary coordinate is still continuous. -/
theorem continuous_val : Continuous Point.val := by
  apply continuous_pi
  intro i
  rw [continuous_def]
  intro U _ x hx
  refine ⟨stem x (i+1), (stem x (i+1)).mem, ?_⟩
  intro z hz
  change z.val i ∈ U
  rw [hz.1 i (Nat.lt_succ_self i)]
  exact hx

def U (F : Finset B) : Set Point := {x | ∀ u ∈ F, Catches x.val u}

theorem mem_U_iff {F : Finset B} {x : Point} :
    x ∈ U F ↔ ∃ k, ∀ n ≥ k, ∀ u ∈ F, u n ∈ row x.val n := by
  rw [← eventually_atTop, eventually_all_finset]
  exact forall_congr' fun _ => forall_congr' fun _ => eventually_atTop.symm

theorem isOpen_U (F : Finset B) : IsOpen (U F) := by
  intro x hx
  obtain ⟨k, hk⟩ := mem_U_iff.mp hx
  let c : Cell := ⟨x, max k F.card, F, (le_max_right _ _).trans (Nat.le_succ _),
    fun n hn => hk n ((le_max_left _ _).trans hn)⟩
  exact ⟨c, c.mem, fun y hy => mem_U_iff.mpr ⟨c.len, hy.2⟩⟩

/-- Lengthen the stem before adding a finite set of requirements. -/
theorem dense_U (F : Finset B) : Dense (U F) := by
  apply dense_iff_inter_open.mpr
  rintro V hV ⟨x, hx⟩
  obtain ⟨c, _, hc⟩ := basic_at hV hx
  let G := c.F ∪ F
  let k := max c.len G.card
  let y : Point := ⟨fun n => if h : k ≤ n then
    (alphabet n).symm ⟨G.image (fun u => u n),
      Finset.card_image_le.trans ((le_max_right _ _).trans (h.trans (Nat.le_succ _)))⟩
    else c.center.val n⟩
  have old (n : ℕ) (hn : n < k) : y.val n = c.center.val n := by
    simp only [y, dite_eq_right (not_le.mpr hn)]
  have tail (n : ℕ) (hn : k ≤ n) (u : B) (hu : u ∈ G) : u n ∈ row y.val n := by
    simp only [row, y, dite_eq_left hn, Equiv.apply_symm_apply]
    exact Finset.mem_image_of_mem _ hu
  refine ⟨y, hc ⟨fun i hi => old i (hi.trans_le (le_max_left _ _)), ?_⟩,
    mem_U_iff.mpr ⟨k, fun n hn u hu => tail n hn u (Finset.mem_union_right _ hu)⟩⟩
  intro n hn u hu
  by_cases he : k ≤ n
  · exact tail n he u (Finset.mem_union_left _ hu)
  · simpa only [row, old n (lt_of_not_ge he)] using c.sat n hn u hu

/-- The countable family of prefix permutations which swap at most two
letters in each affected alphabet suffices to reach every tail-equivalent
point. -/
abbrev Swap := Σ k : ℕ, Fin k → ℕ × ℕ

def perm (p : Swap) (x : Point) : Point :=
  ⟨fun i => if h : i < p.1 then
    Equiv.swap (p.2 ⟨i,h⟩).1 (p.2 ⟨i,h⟩).2 (x.val i) else x.val i⟩

theorem perm_large (p : Swap) (x : Point) {i : ℕ} (h : p.1 ≤ i) :
    (perm p x).val i = x.val i := by
  simp only [perm, dite_eq_right (not_lt.mpr h)]

theorem involutive_perm (p : Swap) : Function.Involutive (perm p) := by
  rintro ⟨v⟩
  apply congrArg Point.mk
  funext i
  by_cases h : i < p.1
  · simp only [perm, dite_eq_left h, Equiv.swap_apply_self]
  · simp only [perm, dite_eq_right h]

/-- Lengthen the stem past the support before applying a permutation. -/
theorem continuous_perm (p : Swap) : Continuous (perm p) := by
  rw [continuous_def]
  intro V hV x hx
  obtain ⟨a, ha, hav⟩ := basic_at hV (show perm p x ∈ V from hx)
  let k := max a.len p.1
  let c : Cell := ⟨x, k, a.F, a.card.trans (Nat.succ_le_succ (le_max_left _ _)), by
    intro n hn u hu
    simpa only [row, perm_large p x ((le_max_right _ _).trans hn)]
      using ha.2 n ((le_max_left _ _).trans hn) u hu⟩
  refine ⟨c, c.mem, ?_⟩
  intro y hy
  have same (i : ℕ) (hi : i < k) : (perm p y).val i = (perm p x).val i := by
    have h : y.val i = x.val i := hy.1 i hi
    simp only [perm, h]
  apply hav
  refine ⟨fun i hi => (same i (hi.trans_le (le_max_left _ _))).trans (ha.1 i hi), ?_⟩
  intro i hi u hu
  by_cases h : i < k
  · simpa only [row, same i h] using ha.2 i hi u hu
  · have hpi := (le_max_right _ _).trans (le_of_not_gt h)
    simpa only [row, perm_large p y hpi] using hy.2 i (le_of_not_gt h) u hu

def swapHomeo (p : Swap) : Point ≃ₜ Point where
  toFun := perm p
  invFun := perm p
  left_inv := involutive_perm p
  right_inv := involutive_perm p
  continuous_toFun := continuous_perm p
  continuous_invFun := continuous_perm p

theorem perm_tail (p : Swap) (x : Point) : Tail x.val (perm p x).val :=
  ⟨p.1, fun _ hi => (perm_large p x hi).symm⟩

/-- Repair the finitely many initial rows by copying the center. -/
theorem saturation (c : Cell) (x : Point) :
    x ∈ U c.F ↔ ∃ p : Swap, perm p x ∈ c.basic := by
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := mem_U_iff.mp hx
    let p : Swap := ⟨max c.len k, fun j => (x.val j, c.center.val j)⟩
    have old (i : ℕ) (h : i < max c.len k) : (perm p x).val i = c.center.val i := by
      simp only [p, perm, dite_eq_left h, Equiv.swap_apply_left]
    refine ⟨p, fun i hi => old i (hi.trans_le (le_max_left _ _)), ?_⟩
    intro i hi u hu
    by_cases h : i < max c.len k
    · simpa only [row, old i h] using c.sat i hi u hu
    · have hp : p.1 ≤ i := le_of_not_gt h
      simpa only [row, perm_large p x hp] using hk i ((le_max_right _ _).trans hp) u hu
  · rintro ⟨p, hp⟩
    apply mem_U_iff.mpr
    refine ⟨max c.len p.1, ?_⟩
    intro i hi u hu
    simpa only [row, perm_large p x ((le_max_right _ _).trans hi)]
      using hp.2 i ((le_max_left _ _).trans hi) u hu

/-- An invariant Borel event of the original space is meager or comeager
in the finer topology. Countably many swaps suffice on the saturation. -/
theorem zero_one (D : Set B) (hD : MeasurableSet D)
    (hinv : ∀ s t, Tail s t → (s ∈ D ↔ t ∈ D)) :
    IsMeagre (Point.val ⁻¹' D) ∨ Point.val ⁻¹' D ∈ residual Point := by
  let : MeasurableSpace Point := borel Point
  have : BorelSpace Point := ⟨rfl⟩
  obtain ⟨V, hV, he⟩ := (continuous_val.measurable hD).residualEq_isOpen
  have hres := eventuallyEqSet_iff.mp he
  by_cases hm : IsMeagre (Point.val ⁻¹' D)
  · exact Or.inl hm
  right
  have hne : V.Nonempty := by
    by_contra h
    apply hm
    exact hres.mono fun x hx hd => h ⟨x, hx.mp hd⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨c, _, hcv⟩ := basic_at hV hx
  have ht (p : Swap) : ∀ᶠ y in residual Point,
      (perm p y).val ∈ D ↔ perm p y ∈ V :=
    (tendsto_residual_of_isOpenMap (continuous_perm p) (swapHomeo p).isOpenMap).eventually hres
  filter_upwards [residual_of_dense_open (isOpen_U c.F) (dense_U c.F),
    eventually_countable_forall.mpr ht] with y hy hy'
  obtain ⟨p, hp⟩ := (saturation c y).mp hy
  exact (hinv _ _ (perm_tail p y)).mpr ((hy' p).mpr (hcv hp))

theorem generically_constant (f : B → B) (hf : Measurable f)
    (hi : ∀ s t, Tail s t → f s = f t) :
    ∃ y : B, ∀ᶠ x in residual Point, f x.val = y := by
  have digit (i : ℕ) : ∃ k : ℕ, ∀ᶠ x in residual Point, f x.val i = k := by
    by_contra hn
    have hm (k : ℕ) : ∀ᶠ x in residual Point, f x.val i ≠ k := by
      have ha : MeasurableSet {s : B | f s i = k} :=
        ((measurable_pi_apply i).comp hf) (measurableSet_singleton _)
      exact (zero_one _ ha (fun s t h => by simp only [mem_ofPred_eq, hi s t h])).resolve_right
        (fun he => hn ⟨k,he⟩)
    obtain ⟨x,hx⟩ := (dense_of_mem_residual (eventually_countable_forall.mpr hm)).nonempty
    exact hx (f x.val i) rfl
  choose y hy using digit
  exact ⟨y, (eventually_countable_forall.mpr hy).mono fun _ h => funext h⟩

end Fine

open Fine in
/-- The residual constant value is chosen before the putative branch.
A point in the intersection with U_{y,z} captures both. -/
theorem capture (f : B → B) (hf : Measurable f) (hi : ∀ s t, Tail s t → f s = f t) :
    ∃ y : B, ∀ z : B, ∃ s : B, f s = y ∧ Catches s y ∧ Catches s z := by
  obtain ⟨y, hy⟩ := generically_constant f hf hi
  refine ⟨y, fun z => ?_⟩
  obtain ⟨x, hx, he⟩ := (dense_of_mem_residual hy).inter_open_nonempty _
    (isOpen_U {y,z}) (dense_U {y,z}).nonempty
  exact ⟨x.val, he, hx y (by simp), hx z (by simp)⟩

#print axioms capture
end
end InvariantsUniversality.DoubleLarge
