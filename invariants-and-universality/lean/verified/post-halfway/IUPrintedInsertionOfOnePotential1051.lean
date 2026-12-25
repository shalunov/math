module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace InvariantsAndUniversality.Insertion1051

private theorem borelPreorder_separator {T : Type*} [TopologicalSpace T]
    [PolishSpace T] [MeasurableSpace T] [BorelSpace T]
    (Q : T → T → Prop) (hRefl : ∀ x, Q x x)
    (hTrans : ∀ {x y z}, Q x y → Q y z → Q x z)
    (hQ : MeasurableSet {u : T × T | Q u.1 u.2})
    (A B : Set T) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hNo : ∀ x ∈ A, ∀ y ∈ B, ¬ Q x y) :
    ∃ W : Set T, MeasurableSet W ∧ A ⊆ W ∧ Disjoint W B ∧
      (∀ ⦃x y⦄, x ∈ W → Q x y → y ∈ W) := by
  classical
  let D : Set T := Prod.fst '' {u : T × T | Q u.1 u.2 ∧ u.2 ∈ B}
  let up (C : Set T) : Set T :=
    Prod.snd '' {u : T × T | Q u.1 u.2 ∧ u.1 ∈ C}
  have hDa : AnalyticSet D :=
    (hQ.inter (measurable_snd hB)).analyticSet_image measurable_fst
  have hCa (C : Set T) (hC : MeasurableSet C) : AnalyticSet (up C) :=
    (hQ.inter (measurable_fst hC)).analyticSet_image measurable_snd
  have hBD : B ⊆ D := by
    intro y hy
    exact ⟨(y, y), ⟨hRefl y, hy⟩, rfl⟩
  have hAD : Disjoint A D := by
    apply Set.disjoint_left.mpr
    intro x hx hxD
    rcases hxD with ⟨⟨u, v⟩, ⟨huv, hv⟩, he⟩
    change u = x at he
    exact hNo x hx v hv (he ▸ huv)
  let ClosedAway := {C : Set T // MeasurableSet C ∧ Disjoint C D}
  have hStep (C : ClosedAway) : ∃ C' : ClosedAway, up C.1 ⊆ C'.1 := by
    have hDis : Disjoint (up C.1) D := by
      apply Set.disjoint_left.mpr
      intro y hy hyD
      rcases hy with ⟨⟨x, u⟩, ⟨hxu, hx⟩, heu⟩
      rcases hyD with ⟨⟨v, z⟩, ⟨hvz, hz⟩, hev⟩
      change u = y at heu
      change v = y at hev
      have hxy : Q x y := heu ▸ hxu
      have hyz : Q y z := hev ▸ hvz
      exact Set.disjoint_left.mp C.2.2 hx
        ⟨(x, z), ⟨hTrans hxy hyz, hz⟩, rfl⟩
    obtain ⟨U, hCU, hDU, hUm⟩ := (hCa C.1 C.2.1).measurablySeparable hDa hDis
    exact ⟨⟨U, hUm, hDU.symm⟩, hCU⟩
  choose next hNext using hStep
  let C : ℕ → ClosedAway := Nat.rec ⟨A, hA, hAD⟩ (fun _ V => next V)
  let W : Set T := ⋃ n, (C n).1
  refine ⟨W, MeasurableSet.iUnion (fun n => (C n).2.1), ?_, ?_, ?_⟩
  · exact fun x hx => mem_iUnion.mpr ⟨0, hx⟩
  · apply Set.disjoint_left.mpr
    intro y hy hyB
    obtain ⟨n, hn⟩ := mem_iUnion.mp hy
    exact Set.disjoint_left.mp (C n).2.2 hn (hBD hyB)
  · intro x y hx hxy
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    have hUp : y ∈ up (C n).1 := ⟨(x, y), ⟨hxy, hn⟩, rfl⟩
    have hy : y ∈ (C (n + 1)).1 := hNext (C n) hUp
    exact mem_iUnion.mpr ⟨n + 1, hy⟩

/-- InvariantChoice.tex 3238–3245 (inv:insertion), Theorem 10.5.1.
The ENNReal comparison represents the printed comparison of a real
difference with an extended nonnegative cost, including infinite costs. -/
theorem printed_10_5_1_insertion_of_one_potential
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    (c : S × S → ℝ≥0∞) (hc : Measurable c)
    (hDiag : ∀ x : S, c (x, x) = 0)
    (hTri : ∀ x y z : S, c (x, z) ≤ c (x, y) + c (y, z))
    (f h : S → ℝ) (hf : Measurable f) (hh : Measurable h)
    (hfBound : ∃ M : ℝ, ∀ x, |f x| ≤ M)
    (hhBound : ∃ M : ℝ, ∀ x, |h x| ≤ M)
    (hCompat : ∀ x y, ENNReal.ofReal (f x - h y) ≤ c (x, y)) :
    ∃ g : S → ℝ, Measurable g ∧ (∃ M : ℝ, ∀ x, |g x| ≤ M) ∧
      (∀ x, f x ≤ g x ∧ g x ≤ h x) ∧
      (∀ x y, ENNReal.ofReal (g x - g y) ≤ c (x, y)) := by
  classical
  obtain ⟨τ, hτB, hτP⟩ := (inferInstance : StandardBorelSpace S).polish
  let _ : TopologicalSpace S := τ
  let _ : BorelSpace S := hτB
  let _ : PolishSpace S := hτP
  let T := S × ℝ
  let Q (u v : T) : Prop :=
    v.2 ≤ u.2 ∧ c (u.1, v.1) ≤ ENNReal.ofReal (u.2 - v.2)
  have hRefl (u : T) : Q u u := by
    exact ⟨le_rfl, by simp [hDiag]⟩
  have hTrans {u v w : T} (huv : Q u v) (hvw : Q v w) : Q u w := by
    refine ⟨hvw.1.trans huv.1, ?_⟩
    calc
      c (u.1, w.1) ≤ c (u.1, v.1) + c (v.1, w.1) := hTri _ _ _
      _ ≤ ENNReal.ofReal (u.2 - v.2) + ENNReal.ofReal (v.2 - w.2) :=
        add_le_add huv.2 hvw.2
      _ = ENNReal.ofReal (u.2 - w.2) := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr huv.1) (sub_nonneg.mpr hvw.1),
          show u.2 - v.2 + (v.2 - w.2) = u.2 - w.2 by linarith]
  have hQ : MeasurableSet {p : T × T | Q p.1 p.2} := by
    have ht : Measurable (fun p : T × T => p.1.2) := measurable_snd.comp measurable_fst
    have hs : Measurable (fun p : T × T => p.2.2) := measurable_snd.comp measurable_snd
    have hx : Measurable (fun p : T × T => p.1.1) := measurable_fst.comp measurable_fst
    have hy : Measurable (fun p : T × T => p.2.1) := measurable_fst.comp measurable_snd
    exact (measurableSet_le hs ht).inter
      (measurableSet_le (hc.comp (hx.prodMk hy)) (ENNReal.measurable_ofReal.comp (ht.sub hs)))
  let A : Set T := {u | u.2 < f u.1}
  let B : Set T := {v | h v.1 < v.2}
  have hA : MeasurableSet A := measurableSet_lt measurable_snd (hf.comp measurable_fst)
  have hB : MeasurableSet B := measurableSet_lt (hh.comp measurable_fst) measurable_snd
  have hNo : ∀ u ∈ A, ∀ v ∈ B, ¬ Q u v := by
    intro u hu v hv huV
    change u.2 < f u.1 at hu
    change h v.1 < v.2 at hv
    have hLt : u.2 - v.2 < f u.1 - h v.1 := by linarith
    exact (not_lt_of_ge ((hCompat u.1 v.1).trans huV.2))
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sub_nonneg.mpr huV.1)).mpr hLt)
  obtain ⟨W, hWM, hAW, hWB, hUp⟩ := borelPreorder_separator Q hRefl hTrans hQ A B hA hB hNo
  let V (x : S) : Set ℝ := {t | (x, t) ∈ W}
  let g (x : S) : ℝ := sSup (V x)
  have hDown (x : S) {t s : ℝ} (ht : t ∈ V x) (hs : s ≤ t) : s ∈ V x :=
    hUp ht (show Q (x, t) (x, s) from ⟨hs, by simp [hDiag]⟩)
  have hFloor (x : S) {t : ℝ} (ht : t < f x) : t ∈ V x :=
    hAW (show (x, t) ∈ A from ht)
  have hCeil (x : S) {t : ℝ} (ht : t ∈ V x) : t ≤ h x :=
    le_of_not_gt fun hb => Set.disjoint_left.mp hWB ht (show (x, t) ∈ B from hb)
  have hNe (x : S) : (V x).Nonempty := ⟨f x - 1, hFloor x (by linarith)⟩
  have hBd (x : S) : BddAbove (V x) := ⟨h x, fun _ ht => hCeil x ht⟩
  have hLow (x : S) : f x ≤ g x := by
    by_contra! hbad
    obtain ⟨t, hgt, htf⟩ := exists_between hbad
    exact (not_le_of_gt hgt) (le_csSup (hBd x) (hFloor x htf))
  have hHigh (x : S) : g x ≤ h x :=
    csSup_le (hNe x) fun _ ht => hCeil x ht
  have hg : Measurable g := by
    apply measurable_of_Ioi
    intro a
    let P : ℚ → Set S := fun q =>
      if a < (q : ℝ) then (fun x : S => (x, (q : ℝ))) ⁻¹' W else ∅
    have hP (q : ℚ) : MeasurableSet (P q) := by
      dsimp only [P]
      split
      · exact (measurable_id.prodMk measurable_const) hWM
      · exact MeasurableSet.empty
    have he : g ⁻¹' Ioi a = ⋃ q, P q := by
      ext x
      constructor
      · intro hx
        have ha : a < sSup (V x) := hx
        obtain ⟨t, ht, hat⟩ := (lt_csSup_iff (hBd x) (hNe x)).mp ha
        obtain ⟨q, haq, hqt⟩ := exists_rat_btwn hat
        have hq : (q : ℝ) ∈ V x := hDown x ht hqt.le
        have hpre : x ∈ (fun z : S => (z, (q : ℝ))) ⁻¹' W := by
          change (q : ℝ) ∈ V x
          exact hq
        exact mem_iUnion.mpr ⟨q, by simpa only [P, ite_eq_left haq] using hpre⟩
      · intro hx
        obtain ⟨q, hq⟩ := mem_iUnion.mp hx
        by_cases haq : a < (q : ℝ)
        · have hpre : x ∈ (fun z : S => (z, (q : ℝ))) ⁻¹' W := by
            simpa only [P, ite_eq_left haq] using hq
          have hm : (q : ℝ) ∈ V x := by
            change x ∈ (fun z : S => (z, (q : ℝ))) ⁻¹' W
            exact hpre
          exact haq.trans_le (le_csSup (hBd x) hm)
        · simp only [P, ite_eq_right haq, mem_empty_iff_false] at hq
    rw [he]
    exact MeasurableSet.iUnion hP
  have hgBound : ∃ M : ℝ, ∀ x, |g x| ≤ M := by
    obtain ⟨F, hF⟩ := hfBound
    obtain ⟨H, hH⟩ := hhBound
    refine ⟨max F H, fun x => abs_le.mpr ⟨?_, ?_⟩⟩
    · exact (neg_le_neg (le_max_left F H)).trans ((abs_le.mp (hF x)).1.trans (hLow x))
    · exact (hHigh x).trans ((abs_le.mp (hH x)).2.trans (le_max_right F H))
  refine ⟨g, hg, hgBound, fun x => ⟨hLow x, hHigh x⟩, ?_⟩
  intro x y
  by_cases hcTop : c (x, y) = ∞
  · rw [hcTop]
    exact le_top
  · let e := (c (x, y)).toReal
    have he₀ : 0 ≤ e := ENNReal.toReal_nonneg
    have he : ENNReal.ofReal e = c (x, y) := ENNReal.ofReal_toReal hcTop
    have hl : g x ≤ g y + e := by
      apply csSup_le (hNe x)
      intro t ht
      have hQxy : Q (x, t) (y, t - e) := by
        refine ⟨sub_le_self _ he₀, ?_⟩
        change c (x, y) ≤ ENNReal.ofReal (t - (t - e))
        rw [show t - (t - e) = e by linarith, he]
      have huw : t - e ∈ V y := hUp ht hQxy
      have hle : t - e ≤ g y := le_csSup (hBd y) huw
      linarith
    exact (ENNReal.ofReal_le_ofReal (show g x - g y ≤ e by linarith)).trans_eq he

#print axioms printed_10_5_1_insertion_of_one_potential

end InvariantsAndUniversality.Insertion1051
