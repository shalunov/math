module

public import Mathlib.Data.Nat.Pairing
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.Measure.Haar.Basic

@[expose] public section

open Set Function Filter MeasureTheory
open scoped Topology ENNReal

namespace InvariantsUniversality.JPCube

abbrev Cantor := ℕ → Bool

/-- The coordinates in `F` are free, and all remaining bits have their value in `a`. -/
def cube (a : Cantor) (F : Set ℕ) : Set Cantor :=
  {x | ∀ i ∉ F, x i = a i}

def ColumnInfinite {J : Type*} (col : ℕ → J) : Prop :=
  ∀ j, (col ⁻¹' {j}).Infinite

def LocalFree {J : Type*} (col : ℕ → J) (F : Set ℕ) : Prop :=
  ∀ j, (F ∩ col ⁻¹' {j}).Infinite

theorem exists_bit_ge {J : Type*} {col : ℕ → J} (hcol : ColumnInfinite col)
    (j : J) (N : ℕ) : ∃ b, N ≤ b ∧ col b = j := by
  by_contra h
  apply hcol j
  apply (Set.finite_lt_nat N).subset
  intro b hb
  have hbj : col b = j := hb
  exact lt_of_not_ge fun hNb => h ⟨b, hNb, hbj⟩

def flip (S : Finset ℕ) (x : Cantor) : Cantor :=
  fun i => if i ∈ S then !x i else x i

theorem flip_flip (S : Finset ℕ) (x : Cantor) : flip S (flip S x) = x := by
  funext i
  by_cases h : i ∈ S <;> simp [flip, h]

theorem flip_commute (S T : Finset ℕ) : Function.Commute (flip S) (flip T) := by
  intro x
  funext i
  by_cases h : i ∈ S <;> by_cases h' : i ∈ T <;> simp [flip, h, h']

theorem continuous_flip (S : Finset ℕ) : Continuous (flip S) := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ S
  · simpa [flip, h, Function.comp_def] using
      (continuous_of_discreteTopology (f := Bool.not)).comp
        (continuous_apply i : Continuous (fun x : Cantor => x i))
  · simpa [flip, h] using (continuous_apply i : Continuous (fun x : Cantor => x i))

noncomputable def flipHomeomorph (S : Finset ℕ) : Cantor ≃ₜ Cantor where
  toEquiv := ⟨flip S, flip S, flip_flip S, flip_flip S⟩
  continuous_toFun := continuous_flip S
  continuous_invFun := continuous_flip S

theorem dense_flip_preimage (S : Finset ℕ) {U : Set Cantor} (hU : Dense U) :
    Dense (flip S ⁻¹' U) :=
  hU.preimage (flipHomeomorph S).isOpenMap

theorem exists_prefix {U : Set Cantor} (ho : IsOpen U) {x : Cantor} (hx : x ∈ U)
    (k : ℕ) : ∃ n, k ≤ n ∧ PiNat.cylinder x n ⊆ U := by
  obtain ⟨_, ⟨y,n,rfl⟩, hy, hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open hx ho
  refine ⟨max k n, le_max_left _ _, ?_⟩
  intro z hz
  apply hsub
  refine PiNat.mem_cylinder_iff.mpr ?_
  intro i hi
  exact (PiNat.mem_cylinder_iff.mp hz i (lt_of_lt_of_le hi (le_max_right k n))).trans
    (PiNat.mem_cylinder_iff.mp hy i hi)

theorem range_bits_locally_free {J : Type*} {col : ℕ → J} (e : ℕ → J)
    (he : Surjective e) {b : ℕ → ℕ} (hb : Injective b)
    (hmatch : ∀ n, col (b n) = e (Nat.unpair n).1) :
    LocalFree col (range b) := by
  intro j
  obtain ⟨u, rfl⟩ := he j
  have hi : Injective (fun v => b (Nat.pair u v)) := fun v w h =>
    (Nat.pair_eq_pair.mp (hb h)).2
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨v, rfl⟩
  exact ⟨⟨_, rfl⟩, by simp [hmatch]⟩

structure Node where
  base : Cantor
  stop : ℕ
  free : Finset ℕ

namespace Node

def box (p : Node) : Set Cantor :=
  {x | ∀ i < p.stop, i ∉ p.free → x i = p.base i}

theorem mem_box_base (p : Node) : p.base ∈ p.box := by
  intro i hi hn
  rfl

theorem box_eq_pi (p : Node) :
    p.box = ((Finset.range p.stop \ p.free : Finset ℕ) : Set ℕ).pi
      (fun i => {p.base i}) := by
  ext x
  simp [box, Set.mem_pi, and_imp]

theorem isOpen_box (p : Node) : IsOpen p.box := by
  rw [box_eq_pi]
  exact isOpen_set_pi (Finset.range p.stop \ p.free).finite_toSet
    (fun _ _ => isOpen_discrete _)

theorem isClosed_box (p : Node) : IsClosed p.box := by
  rw [box_eq_pi]
  exact isClosed_set_pi (fun _ _ => isClosed_singleton)

def Extends (p q : Node) : Prop :=
  p.stop ≤ q.stop ∧ p.free ⊆ q.free ∧
    ∀ i < p.stop, i ∉ p.free → i ∉ q.free ∧ q.base i = p.base i

theorem Extends.refl (p : Node) : p.Extends p :=
  ⟨le_rfl, fun _ h => h, fun _ _ h => ⟨h, rfl⟩⟩

theorem Extends.trans {p q r : Node} (h : p.Extends q) (h' : q.Extends r) :
    p.Extends r := by
  refine ⟨h.1.trans h'.1, fun _ hm => h'.2.1 (h.2.1 hm), ?_⟩
  intro i hi hn
  have hq := h.2.2 i hi hn
  have hr := h'.2.2 i (lt_of_lt_of_le hi h.1) hq.1
  exact ⟨hr.1, hr.2.trans hq.2⟩

theorem Extends.box_mono {p q : Node} (h : p.Extends q) : q.box ⊆ p.box := by
  intro x hx i hi hn
  have hq := h.2.2 i hi hn
  exact (hx i (lt_of_lt_of_le hi h.1) hq.1).trans hq.2

/-- Meet one dense open demand while reserving one chosen new coordinate. -/
theorem step (p : Node) {b : ℕ} (hb : p.stop ≤ b) {U : Set Cantor}
    (hU : IsOpen U) (hUd : Dense U) :
    ∃ q : Node, p.Extends q ∧ b < q.stop ∧ q.free = insert b p.free ∧ q.box ⊆ U := by
  let T := insert b p.free
  let V : Set Cantor := ⋂ R : ↥(T.powerset : Set (Finset ℕ)), flip R.val ⁻¹' U
  have hVo : IsOpen V :=
    isOpen_iInter_of_finite fun R => hU.preimage (continuous_flip R.val)
  have hVd : Dense V :=
    dense_iInter_of_isOpen (fun R => hU.preimage (continuous_flip R.val))
      (fun R => dense_flip_preimage R.val hUd)
  obtain ⟨a, haV, hap⟩ := hVd.exists_mem_open p.isOpen_box ⟨p.base, p.mem_box_base⟩
  obtain ⟨n, hn, hnV⟩ := exists_prefix hVo haV (b+1)
  let q : Node := ⟨a, n, T⟩
  refine ⟨q, ⟨hb.trans (show b ≤ n by omega), fun i hi => Finset.mem_insert_of_mem hi, ?_⟩,
    show b < n by omega, rfl, ?_⟩
  · intro i hi hf
    exact ⟨by simpa [q, T, ne_of_lt (lt_of_lt_of_le hi hb)] using hf, hap i hi hf⟩
  · intro x hx
    let R := T.filter (fun i => x i ≠ a i)
    have hRT : R ⊆ T := Finset.filter_subset _ _
    have hflip : flip R x ∈ PiNat.cylinder a n := by
      refine PiNat.mem_cylinder_iff.mpr ?_
      intro i hi
      by_cases hT : i ∈ T
      · simp only [flip, R, Finset.mem_filter, hT, true_and]
        cases x i <;> cases a i <;> simp
      · have he : x i = a i := hx i hi hT
        simp [flip, R, hT, he]
    have hVR : flip R x ∈ V := hnV hflip
    have hRmem : R ∈ T.powerset := Finset.mem_powerset.mpr hRT
    have hu : flip R (flip R x) ∈ U := mem_iInter.mp hVR ⟨R, hRmem⟩
    simpa [flip_flip] using hu

end Node

private theorem dense_open_capture {A : Set Cantor} (hA : MeasurableSet A)
    (hnA : ¬ IsMeagre A) :
    ∃ p : Node, p.free = ∅ ∧ ∃ U : ℕ → Set Cantor,
      (∀ n, IsOpen (U n)) ∧ (∀ n, Dense (U n)) ∧ p.box ∩ (⋂ n, U n) ⊆ A := by
  obtain ⟨O, hOo, hAO⟩ := hA.residualEq_isOpen
  have hOne : O.Nonempty := by
    by_contra h
    have he : O = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hAe : A =ᵇ (∅ : Set Cantor) := by simpa [he] using hAO
    exact hnA (eventuallyEqSet_empty.mp hAe)
  obtain ⟨a, ha⟩ := hOne
  obtain ⟨k, hk, hsub⟩ := exists_prefix hOo ha 0
  have hgood : {x : Cantor | x ∈ A ↔ x ∈ O} ∈ residual Cantor :=
    eventuallyEqSet_iff.mp hAO
  obtain ⟨D, hDsub, hDG, hDd⟩ := mem_residual.mp hgood
  obtain ⟨U,hU,heq⟩ := hDG.eq_iInter_nat
  let p : Node := ⟨a, k, ∅⟩
  refine ⟨p, rfl, U, hU, ?_, ?_⟩
  · intro n
    exact hDd.mono (by rw [heq]; exact iInter_subset U n)
  · rintro x ⟨hp, hu⟩
    have hg : x ∈ D := by rw [heq]; exact hu
    exact (hDsub hg).mpr (hsub (PiNat.mem_cylinder_iff.mpr
      (fun i hi => hp i hi (by simp [p]))))

/-- Edition VII, Lemma jp:cube, ordinary Borel category clause. -/
theorem exists_cube_of_nonmeagre {J : Type*} [Countable J] {col : ℕ → J}
    (hcol : ColumnInfinite col) {A : Set Cantor} (hA : MeasurableSet A)
    (hnA : ¬ IsMeagre A) :
    ∃ a F, LocalFree col F ∧ cube a F ⊆ A := by
  classical
  let : Nonempty J := ⟨col 0⟩
  obtain ⟨e, he⟩ := exists_surjective_nat J
  obtain ⟨p0, hp0, U, hU, hUd, hA'⟩ := dense_open_capture hA hnA
  have hex (n : ℕ) (p : Node) : ∃ b q, p.stop ≤ b ∧ col b = e (Nat.unpair n).1 ∧
      p.Extends q ∧ b < q.stop ∧ q.free = insert b p.free ∧ q.box ⊆ U n := by
    obtain ⟨b, hb, hbcol⟩ := exists_bit_ge hcol (e (Nat.unpair n).1) p.stop
    obtain ⟨q, hq, hqb, hqf, hqU⟩ := p.step hb (hU n) (hUd n)
    exact ⟨b,q,hb,hbcol,hq,hqb,hqf,hqU⟩
  choose bq q hbq hbcq hqe hqb hqf hqU using hex
  let p : ℕ → Node := Nat.rec p0 (fun n old => q n old)
  let b : ℕ → ℕ := fun n => bq n (p n)
  have hp_step (n) : (p n).Extends (p (n+1)) := hqe n (p n)
  have hpchain (n m : ℕ) (hnm : n ≤ m) : (p n).Extends (p m) := by
    induction m, hnm using Nat.le_induction with
    | base => exact Node.Extends.refl _
    | succ i hi ih => exact ih.trans (hp_step i)
  have hblt (n : ℕ) : b n < (p (n+1)).stop := hqb n (p n)
  have hbge (n : ℕ) : (p n).stop ≤ b n := hbq n (p n)
  have hbstr : StrictMono b := strictMono_nat_of_lt_succ fun n =>
    (hblt n).trans_le (hbge (n+1))
  have hbfree (n : ℕ) : b n ∈ (p (n+1)).free := by
    change bq n (p n) ∈ (q n (p n)).free
    rw [hqf]
    exact Finset.mem_insert_self _ _
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => (p n).box) (fun n => (hp_step n).box_mono)
    (fun n => ⟨_, (p n).mem_box_base⟩) (p 0).isClosed_box.isCompact
    (fun n => (p n).isClosed_box)
  refine ⟨a, range b, range_bits_locally_free e he hbstr.injective (fun n => hbcq n (p n)), ?_⟩
  intro x hx
  have hxall (n : ℕ) : x ∈ (p n).box := by
    intro i hi hn
    have hnot : i ∉ range b := by
      rintro ⟨m, rfl⟩
      rcases le_or_gt (m+1) n with hmn | hnm
      · exact hn ((hpchain (m+1) n hmn).2.1 (hbfree m))
      · have hle : n ≤ m := by omega
        exact (not_lt_of_ge ((hpchain n m hle).1.trans (hbge m))) hi
    exact (hx i hnot).trans ((mem_iInter.mp ha n) i hi hn)
  apply hA'
  refine ⟨hxall 0, mem_iInter.mpr ?_⟩
  intro n
  exact hqU n (p n) (hxall (n+1))


local instance boolXor : AddCommGroup Bool where
  add a b := if a then !b else b
  zero := false
  neg a := a
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  neg_add_cancel := by decide
  add_comm := by decide
  nsmul := @nsmulRec Bool ⟨false⟩ ⟨fun a b => if a then !b else b⟩
  zsmul := @zsmulRec Bool ⟨false⟩ ⟨fun a b => if a then !b else b⟩ ⟨id⟩
    (@nsmulRec Bool ⟨false⟩ ⟨fun a b => if a then !b else b⟩)

/-- Normalized Haar probability of the compact binary group, with pointwise XOR. -/
noncomputable def fairHaar : Measure Cantor :=
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts Cantor)

instance : IsProbabilityMeasure fairHaar := by
  refine ⟨?_⟩
  simpa [fairHaar] using
    (Measure.addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Cantor)))

/-- The normalized group law is invariant under translation by any binary sequence. -/
theorem fairHaar_translate (a : Cantor) :
    fairHaar.map (fun x i => if a i then !x i else x i) = fairHaar := by
  change fairHaar.map (a + ·) = fairHaar
  have : Measure.IsAddLeftInvariant fairHaar := by
    unfold fairHaar
    infer_instance
  exact Measure.IsAddLeftInvariant.map_add_left_eq_self a

private theorem fairHaar_flip (S : Finset ℕ) : fairHaar.map (flip S) = fairHaar := by
  classical
  have hf : (fun x : Cantor => fun i => if decide (i ∈ S) then !x i else x i) = flip S := by
    funext x i
    by_cases h : i ∈ S <;> simp [flip,h]
  rw [← hf]
  exact fairHaar_translate (fun i => decide (i ∈ S))

private theorem fairHaar_flip_preimage (S : Finset ℕ) {K : Set Cantor} (hK : MeasurableSet K) :
    fairHaar (flip S ⁻¹' K) = fairHaar K := by
  rw [← Measure.map_apply (continuous_flip S).measurable hK, fairHaar_flip]

private def hull (K : Set Cantor) (n : ℕ) : Set Cantor :=
  {x | ∃ y ∈ K, x ∈ PiNat.cylinder y n}

private theorem subset_hull (K : Set Cantor) (n : ℕ) : K ⊆ hull K n :=
  fun x hx => ⟨x, hx, PiNat.self_mem_cylinder _ _⟩

private theorem hull_anti (K : Set Cantor) : Antitone (hull K) := by
  intro i j hij x hx
  obtain ⟨y, hy, hxy⟩ := hx
  exact ⟨y, hy, PiNat.cylinder_anti y hij hxy⟩

private theorem isOpen_hull (K : Set Cantor) (n : ℕ) : IsOpen (hull K n) := by
  have h : hull K n = ⋃ y : K, PiNat.cylinder y.val n := by
    ext x
    simp [hull]
  rw [h]
  exact isOpen_iUnion fun y => PiNat.isOpen_cylinder (E := fun _ : ℕ => Bool) _ _

private theorem iInter_hull {K : Set Cantor} (hK : IsClosed K) : ⋂ n, hull K n = K := by
  apply Subset.antisymm _ (subset_iInter (subset_hull K))
  intro x hx
  by_contra hn
  obtain ⟨n, _, hdis⟩ := exists_prefix hK.isOpen_compl (show x ∈ Kᶜ from hn) 0
  obtain ⟨y, hy, hxy⟩ := mem_iInter.mp hx n
  exact hdis ((PiNat.mem_cylinder_comm x y n).mpr hxy) hy

private theorem flip_mem_hull {K : Set Cantor} {n b : ℕ} (hb : n ≤ b) :
    flip {b} ⁻¹' hull K n ⊆ hull K n := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hx
  refine ⟨y,hy,PiNat.mem_cylinder_iff.mpr fun i hi => ?_⟩
  have hne : i ≠ b := ne_of_lt (lt_of_lt_of_le hi hb)
  simpa [flip, hne] using PiNat.mem_cylinder_iff.mp hxy i hi

private theorem exists_hull_cutoff {K : Set Cantor} (hK : IsClosed K) {a : ℝ≥0∞}
    (ha : a < fairHaar K) :
    ∃ n, fairHaar (hull K n) + a < fairHaar K + fairHaar K := by
  have hlim : Tendsto (fun n => fairHaar (hull K n)) atTop (𝓝 (fairHaar K)) := by
    suffices hh : Tendsto (fairHaar ∘ hull K) atTop (𝓝 (fairHaar (⋂ n, hull K n))) by
      rwa [iInter_hull hK] at hh
    exact tendsto_measure_iInter_atTop
      (fun n => (isOpen_hull K n).measurableSet.nullMeasurableSet) (hull_anti K)
      ⟨0, measure_ne_top _ _⟩
  have h : fairHaar K + a < fairHaar K + fairHaar K :=
    ENNReal.add_lt_add_left (measure_ne_top _ _) ha
  exact ((hlim.add tendsto_const_nhds).eventually (eventually_lt_nhds h)).exists

private theorem measure_step {K : Set Cantor} (hK : IsClosed K) {a : ℝ≥0∞}
    (ha : a < fairHaar K) :
    ∃ N : ℕ, ∀ b ≥ N, a < fairHaar (K ∩ flip {b} ⁻¹' K) := by
  obtain ⟨N,hN⟩ := exists_hull_cutoff hK ha
  refine ⟨N, fun b hb => ?_⟩
  let L := flip {b} ⁻¹' K
  have hLK : fairHaar L = fairHaar K := fairHaar_flip_preimage {b} hK.measurableSet
  have hu : K ∪ L ⊆ hull K N := union_subset (subset_hull K N)
    (fun x hx => flip_mem_hull hb (subset_hull K N hx))
  have hm := measure_union_add_inter (μ := fairHaar) K
    (hK.measurableSet.preimage (continuous_flip {b}).measurable)
  change fairHaar (K ∪ L) + fairHaar (K ∩ L) = fairHaar K + fairHaar L at hm
  rw [hLK] at hm
  by_contra! hbad
  exact (not_lt_of_ge (calc
    fairHaar K + fairHaar K = fairHaar (K ∪ L) + fairHaar (K ∩ L) := hm.symm
    _ ≤ fairHaar (hull K N) + a := add_le_add (measure_mono hu) hbad)) hN

private theorem flip_insert {S : Finset ℕ} {i : ℕ} (hi : i ∉ S) (x : Cantor) :
    flip (insert i S) x = flip {i} (flip S x) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flip, hi]
  · simp [flip, h]

/-- Edition VII, Lemma jp:cube, ordinary Borel Haar clause. -/
theorem exists_cube_of_pos_haar {J : Type*} [Countable J] {col : ℕ → J}
    (hcol : ColumnInfinite col) {A : Set Cantor} (hA : MeasurableSet A)
    (hpos : 0 < fairHaar A) :
    ∃ a F, LocalFree col F ∧ cube a F ⊆ A := by
  classical
  let : Nonempty J := ⟨col 0⟩
  obtain ⟨e, he⟩ := exists_surjective_nat J
  obtain ⟨a, hapos, haA⟩ := exists_between hpos
  obtain ⟨K0, h0A, h0comp, h0a⟩ := hA.exists_lt_isCompact haA
  let P := {K : Set Cantor // IsClosed K ∧ a < fairHaar K}
  have hn (n bound : ℕ) (K : P) : ∃ b,
      bound ≤ b ∧ col b = e (Nat.unpair n).1 ∧ a < fairHaar (K.val ∩ flip {b} ⁻¹' K.val) := by
    obtain ⟨N,hN⟩ := measure_step K.property.1 K.property.2
    obtain ⟨b,hb,hbc⟩ := exists_bit_ge hcol (e (Nat.unpair n).1) (max N bound)
    exact ⟨b,(le_max_right N bound).trans hb,hbc,hN b ((le_max_left N bound).trans hb)⟩
  choose next hbge hbcol hbμ using hn
  let step (n : ℕ) (q : ℕ × P) : ℕ × P :=
    let b := next n q.1 q.2
    ⟨b+1, ⟨q.2.val ∩ flip {b} ⁻¹' q.2.val,
      q.2.property.1.inter (q.2.property.1.preimage (continuous_flip {b})),
      hbμ n q.1 q.2⟩⟩
  let q : ℕ → ℕ × P := Nat.rec ⟨0, ⟨K0,h0comp.isClosed,h0a⟩⟩ step
  let K : ℕ → Set Cantor := fun n => (q n).2.val
  let b : ℕ → ℕ := fun n => next n (q n).1 (q n).2
  have hs (n : ℕ) : K (n+1) = K n ∩ flip {b n} ⁻¹' K n := rfl
  have hant : Antitone K := antitone_nat_of_succ_le (fun n => by rw [hs]; exact inter_subset_left)
  have hKclosed (n : ℕ) : IsClosed (K n) := (q n).2.property.1
  have hKa (n : ℕ) : a < fairHaar (K n) := (q n).2.property.2
  have hbstr : StrictMono b := strictMono_nat_of_lt_succ fun n =>
    (Nat.lt_succ_self (b n)).trans_le (hbge (n+1) (q (n+1)).1 (q (n+1)).2)
  let L : Set Cantor := ⋂ n, K n
  have hLclosed : IsClosed L := isClosed_iInter hKclosed
  have hμL : a ≤ fairHaar L := by
    change a ≤ fairHaar (⋂ n, K n)
    rw [hant.measure_iInter (fun n => (hKclosed n).measurableSet.nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    exact le_iInf fun n => (hKa n).le
  have hLne : L.Nonempty := by
    by_contra h
    have hempty : L = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    exact (ne_of_gt (hapos.trans_le hμL)) (by simp [hempty])
  obtain ⟨x,hx⟩ := hLne
  have hKinvar (n m : ℕ) (hm : m < n) {y : Cantor} (hy : y ∈ K n) :
      flip {b m} y ∈ K n := by
    induction n generalizing y with
    | zero => omega
    | succ n ih =>
      have hy' : y ∈ K n ∩ flip {b n} ⁻¹' K n := hs n ▸ hy
      rw [hs n]
      by_cases hmn : m = n
      · subst m
        refine ⟨hy'.2, ?_⟩
        change flip {b n} (flip {b n} y) ∈ K n
        simpa [flip_flip] using hy'.1
      · have hlt : m < n := by omega
        refine ⟨ih hlt hy'.1, ?_⟩
        change flip {b n} (flip {b m} y) ∈ K n
        rw [flip_commute {b n} {b m} y]
        exact ih hlt hy'.2
  have hLinvar (m : ℕ) {y : Cantor} (hy : y ∈ L) : flip {b m} y ∈ L := by
    refine mem_iInter.mpr fun n => ?_
    let k := max n (m+1)
    exact hant (le_max_left _ _)
      (hKinvar k m (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) (mem_iInter.mp hy k))
  have hLfin (S : Finset ℕ) (hS : ∀ i ∈ S, i ∈ range b) {y : Cantor} (hy : y ∈ L) :
      flip S y ∈ L := by
    induction S using Finset.induction_on with
    | empty =>
      have h : flip ∅ y = y := by funext i; simp [flip]
      rwa [h]
    | @insert i S hi ih =>
      obtain ⟨m,rfl⟩ := hS i (Finset.mem_insert_self _ _)
      rw [flip_insert hi]
      exact hLinvar m (ih (fun j hj => hS j (Finset.mem_insert_of_mem hj)))
  refine ⟨x, range b, range_bits_locally_free e he hbstr.injective (fun n => hbcol n (q n).1 (q n).2), ?_⟩
  intro y hy
  have hyL : y ∈ L := by
    by_contra hy'
    obtain ⟨n,_,hdis⟩ := exists_prefix hLclosed.isOpen_compl (show y ∈ Lᶜ from hy') 0
    let S := (Finset.range n).filter (fun i => x i ≠ y i)
    have hS : ∀ i ∈ S, i ∈ range b := by
      intro i hi
      by_contra hni
      exact (Finset.mem_filter.mp hi).2 ((hy i hni).symm)
    have hz : flip S x ∈ PiNat.cylinder y n := by
      refine PiNat.mem_cylinder_iff.mpr fun i hi => ?_
      simp only [flip, S, Finset.mem_filter, Finset.mem_range.mpr hi, true_and]
      cases x i <;> cases y i <;> simp
    exact hdis hz (hLfin S hS hx)
  exact h0A (mem_iInter.mp hyL 0)

end InvariantsUniversality.JPCube

end
