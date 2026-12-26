import IU923Mass
import IU923Oracle

/-! Strict probability thresholds for projections under a supplied Baire-space law.
Each finite-stage certificate lists distinct cylinders and one strict rational
lower bound for the measure of each. Zero-mass cylinders can be omitted. -/

open Set MeasureTheory
open InvariantsUniversality.JPCube.Effective
open scoped ENNReal

namespace IU923
namespace Law

abbrev Frac := ℕ × ℕ
abbrev Query := List ℕ × Frac

/-- The denominator is encoded by its predecessor, as in law. -/
noncomputable def val (a : Frac) : ℝ≥0∞ := (a.1 : ℝ≥0∞) / (a.2 + 1)

def plus (a b : Frac) : Frac :=
  (a.1 * (b.2 + 1) + b.1 * (a.2 + 1), (a.2 + 1) * (b.2 + 1) - 1)

def total (l : List Query) : Frac := l.foldr (fun a v => plus a.2 v) (0, 0)

theorem val_plus (a b : Frac) : val (plus a b) = val a + val b := by
  have h : 1 ≤ (a.2 + 1) * (b.2 + 1) := Nat.succ_le_of_lt (by positivity)
  simp only [val, plus, ← Nat.cast_one (R := ℝ≥0∞), ← Nat.cast_add, Nat.sub_add_cancel h]
  push_cast
  rw [ENNReal.add_div, ENNReal.mul_div_mul_right _ _ (by positivity) (by finiteness),
    mul_comm (a.2 + 1 : ℝ≥0∞) (b.2 + 1 : ℝ≥0∞),
    ENNReal.mul_div_mul_right _ _ (by positivity) (by finiteness)]

theorem val_lt (a b : Frac) :
    val a < val b ↔ a.1 * (b.2 + 1) < b.1 * (a.2 + 1) := by
  rw [val, val, ENNReal.div_lt_iff (Or.inl (by positivity)) (Or.inr (by simp)),
    ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul,
    ENNReal.lt_div_iff_mul_lt (Or.inl (by positivity)) (Or.inl (by finiteness))]
  exact_mod_cast Iff.rfl

theorem val_between {x y : ℝ≥0∞} (h : x < y) : ∃ a : Frac, x < val a ∧ val a < y := by
  obtain ⟨q, hq, hx, hy⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
  have e : ENNReal.ofReal (q : ℝ) = val (q.num.toNat, q.den - 1) := by
    have hn : (q.num : ℝ) = (q.num.toNat : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)).symm
    have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    rw [Rat.cast_def, hn, ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
    simp only [val, ← Nat.cast_one (R := ℝ≥0∞), ← Nat.cast_add, Nat.sub_add_cancel q.den_pos]
  refine ⟨(q.num.toNat, q.den - 1), ?_⟩
  rw [← e]
  exact ⟨hx, hy⟩

theorem val_nil : val (total []) = 0 := by simp [total, val]

theorem val_cons (a : Query) (l : List Query) :
    val (total (a :: l)) = val a.2 + val (total l) :=
  val_plus _ _

/-- List only cylinders carrying positive mass. The induction splits the
available strict margin between the head and the remaining finite sum. -/
theorem finite_certificate (f : List ℕ → ℝ≥0∞) (s : Finset (List ℕ)) {x : ℝ≥0∞}
    (h : x < ∑ u ∈ s, f u) :
    ∃ l : List Query, (l.map Prod.fst).Nodup ∧ x < val (total l) ∧
      ∀ a ∈ l, a.1 ∈ s ∧ val a.2 < f a.1 := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp at h
  | @insert u s hu ih =>
    rw [Finset.sum_insert hu] at h
    by_cases hz : f u = 0
    · rw [hz, zero_add] at h
      obtain ⟨l, hn, hl, hp⟩ := ih h
      exact ⟨l, hn, hl, fun a ha =>
        ⟨Finset.mem_insert_of_mem (hp a ha).1, (hp a ha).2⟩⟩
    by_cases hs : ∑ v ∈ s, f v = 0
    · rw [hs, add_zero] at h
      obtain ⟨a, ha, he⟩ := val_between h
      refine ⟨[(u, a)], by simp, by simpa [val_cons, val_nil] using ha, ?_⟩
      simp [he]
    obtain ⟨y, hy, z, hzsum, hx⟩ := ENNReal.exists_lt_add_of_lt_add h hz hs
    obtain ⟨a, ha, he⟩ := val_between hy
    obtain ⟨l, hn, hl, hp⟩ := ih hzsum
    refine ⟨(u, a) :: l, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, hn⟩
      intro hmem
      obtain ⟨b, hb, heq⟩ := List.mem_map.mp hmem
      change b.1 = u at heq
      exact hu (heq ▸ (hp b hb).1)
    · rw [val_cons]
      exact hx.trans (ENNReal.add_lt_add ha hl)
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hm
      · exact ⟨Finset.mem_insert_self _ _, he⟩
      · exact ⟨Finset.mem_insert_of_mem (hp b hm).1, (hp b hm).2⟩

theorem total_le (f : List ℕ → ℝ≥0∞) (l : List Query)
    (hl : ∀ a ∈ l, val a.2 < f a.1) :
    val (total l) ≤ ((l.map Prod.fst).map f).sum := by
  induction l with
  | nil => simp [val_nil]
  | cons a l ih =>
    rw [val_cons, List.map_cons, List.map_cons, List.sum_cons]
    exact add_le_add (hl a List.mem_cons_self).le (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))

theorem cyl_measurable (u : List ℕ) : MeasurableSet (cyl u) := by
  unfold cyl
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurableSet_singleton _).preimage (measurable_pi_apply _)

theorem digits_cyl {y : B} {u : List ℕ} (h : y ∈ cyl u) :
    Mass.digits y u.length = u := by
  exact (congrArg List.ofFn (funext h)).trans (List.ofFn_get u)

theorem cyl_disjoint {u v : List ℕ} (he : u.length = v.length) (hn : u ≠ v) :
    Disjoint (cyl u) (cyl v) := by
  refine Set.disjoint_left.mpr fun x hx hy => hn ?_
  exact (digits_cyl hx).symm.trans ((congrArg (Mass.digits x) he).trans (digits_cyl hy))

def certified (R : List ℕ → Prop) (O : Query → Prop) (d : Frac) : Prop :=
  ∃ l : List Query, (l.map Prod.fst).Nodup ∧ val d < val (total l) ∧
    ∀ a ∈ l, R a.1 ∧ O a

def truth (ν : Measure B) (a : Query) : Prop := val a.2 < ν (cyl a.1)

theorem certified_mono {R : List ℕ → Prop} {O O' : Query → Prop} {d : Frac}
    (h : certified R O d) (ho : ∀ a, O a → O' a) : certified R O' d := by
  obtain ⟨l, hn, he, hl⟩ := h
  exact ⟨l, hn, he, fun a ha => ⟨(hl a ha).1, ho a (hl a ha).2⟩⟩

/-- For any family of equal-length words, strict lower estimates of
the union are equivalent to finite certificates from the cylinder tests. -/
theorem certificate_iff (ν : Measure B) {R : List ℕ → Prop} {n : ℕ}
    (len : ∀ u, R u → u.length = n) (d : Frac) :
    val d < ν (⋃ u : {u // R u}, cyl u.val) ↔ certified R (truth ν) d := by
  let f (u : List ℕ) := ν (cyl u)
  constructor
  · intro h
    have hsum := h.trans_le (measure_iUnion_le _)
    rw [ENNReal.tsum_eq_iSup_sum] at hsum
    obtain ⟨s, hs⟩ := lt_iSup_iff.mp hsum
    have hfin : val d < ∑ u ∈ s.image Subtype.val, f u := by
      rw [Finset.sum_image Subtype.val_injective.injOn]
      exact hs
    obtain ⟨l, hn, hl, hp⟩ := finite_certificate f _ hfin
    refine ⟨l, hn, hl, fun a ha => ⟨?_, (hp a ha).2⟩⟩
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (hp a ha).1
    exact hu ▸ u.property
  · rintro ⟨l, hn, hl, hp⟩
    let s := (l.map Prod.fst).toFinset
    have hs (u) (hu : u ∈ s) : R u := by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
      exact (hp a ha).1
    have hd : (s : Set (List ℕ)).PairwiseDisjoint cyl :=
      fun u hu v hv => cyl_disjoint ((len u (hs _ hu)).trans (len v (hs _ hv)).symm)
    have hsub : (⋃ u ∈ s, cyl u) ⊆ ⋃ u : {u // R u}, cyl u.val :=
      iUnion₂_subset fun u hu => subset_iUnion (fun v : {v // R v} => cyl v.val) ⟨u, hs _ hu⟩
    have hm := measure_mono (μ := ν) hsub
    rw [measure_biUnion_finset hd (fun u _ => cyl_measurable u), List.sum_toFinset _ hn] at hm
    exact hl.trans_le ((total_le f l (fun a ha => (hp a ha).2)).trans hm)

open Mass (digits take_digits fetch_digits)
open Encodable (encode)

def tagTest (t : PR) (i k : ℕ) (u v : List ℕ) : ℕ :=
  run t (Nat.pair (encode ((u.take k).map fun m => Nat.pair m i)) (encode (v.take k)))

def acceptsWord (t : PR) (i n : ℕ) (d u : List ℕ) : Prop :=
  u.length = n ∧ ∃ v : List ℕ, v.length = n ∧ (∀ j < n, fetch v j ≤ fetch d j) ∧
    ∀ k ≤ n, tagTest t i k u v = 0

def tagged (i : ℕ) (y : B) := natTag id (y, i)

theorem tagged_continuous (i : ℕ) : Continuous (tagged i) :=
  continuous_pi fun j => (continuous_of_discreteTopology (f := fun m => Nat.pair m i)).comp
    (continuous_apply j)

theorem tagTest_digits (t : PR) (i : ℕ) {k n : ℕ} (hk : k ≤ n) (y v : B) :
    tagTest t i k (digits y n) (digits v n) =
      run t (Nat.pair (pre (tagged i y) k) (pre v k)) := by
  rw [tagTest, take_digits _ hk, take_digits _ hk, digits, List.map_ofFn]
  rfl

theorem acceptsWord_iff (t : PR) (i n : ℕ) (b y : B) :
    acceptsWord t i n (digits b n) (digits y n) ↔ y ∈ stage t (tagged i) b n := by
  constructor
  · rintro ⟨_, v, hv, hb, ht⟩
    let z : BoundString b n := fun j =>
      ⟨fetch v j, Nat.lt_succ_of_le ((hb j j.isLt).trans_eq (fetch_digits b j.isLt))⟩
    have he : digits (pad z) n = v := by
      refine List.ext_getElem (by simp [digits, hv]) ?_
      intro j hj hj'
      simp [digits, pad, z, fetch, hj']
    refine ⟨z, fun k => ?_⟩
    have hk := Nat.le_of_lt_succ k.isLt
    rw [← tagTest_digits t i hk, he]
    exact ht _ hk
  · rintro ⟨v, hv⟩
    refine ⟨by simp [digits], digits (pad v) n, by simp [digits], ?_, ?_⟩
    · intro j hj
      rw [fetch_digits _ hj, fetch_digits _ hj, pad, dite_eq_left hj]
      exact Nat.le_of_lt_succ (v _).isLt
    · intro k hk
      rw [tagTest_digits _ _ hk]
      exact hv ⟨k, Nat.lt_succ_of_le hk⟩

theorem stage_cylinders (t : PR) (i n : ℕ) (b : B) :
    stage t (tagged i) b n = ⋃ u : {u // acceptsWord t i n (digits b n) u}, cyl u.val := by
  ext y
  rw [← acceptsWord_iff, mem_iUnion]
  constructor
  · intro h
    refine ⟨⟨digits y n, h⟩, ?_⟩
    intro j
    change y j = (digits y n)[j.val]
    simp [digits]
  · rintro ⟨⟨u, hu⟩, hy⟩
    have e := digits_cyl (u := u) hy
    rw [hu.1] at e
    rwa [e]

def matrix (t : PR) (O : Query → Prop) (b : B) (z : ℕ × Frac) : Prop :=
  ∃ d : Frac, val z.2 < val d ∧
    ∀ n, certified (acceptsWord t z.1 n (digits b n)) O d

theorem matrix_mono {t : PR} {O O' : Query → Prop} {b : B} {z : ℕ × Frac}
    (h : matrix t O b z) (ho : ∀ a, O a → O' a) : matrix t O' b z := by
  obtain ⟨d, hd, hm⟩ := h
  exact ⟨d, hd, fun n => certified_mono (hm n) ho⟩

theorem projection_iff (ν : Measure B) [IsProbabilityMeasure ν] (t : PR) (z : ℕ × Frac) :
    val z.2 < ν {y | ∃ w, accepts t (tagged z.1) y w} ↔ ∃ b, matrix t (truth ν) b z := by
  rw [threshold_projection_iff ν (tagged_continuous _) t]
  have he (d : Frac) (b : B) (n : ℕ) :
      val d < ν (stage t (tagged z.1) b n) ↔
        certified (acceptsWord t z.1 n (digits b n)) (truth ν) d := by
    rw [stage_cylinders]
    exact certificate_iff ν (n := n) (fun _ h => h.1) d
  constructor
  · rintro ⟨a, b, ha, hs⟩
    obtain ⟨d, hd, hda⟩ := val_between ha
    exact ⟨b, d, hd, fun n => (he d b n).mp (hda.trans (hs n))⟩
  · rintro ⟨b, d, hd, hs⟩
    exact ⟨val d, b, hd, fun n => (he d b n).mpr (hs n)⟩

open Primrec in
theorem plus_prim : Primrec₂ plus := by
  have ha : Primrec (fun z : Frac × Frac => z.1.2 + 1) := succ.comp (snd.comp fst)
  have hb : Primrec (fun z : Frac × Frac => z.2.2 + 1) := succ.comp (snd.comp snd)
  exact ((nat_add.comp (nat_mul.comp (fst.comp fst) hb)
    (nat_mul.comp (fst.comp snd) ha)).pair
      (nat_sub.comp (nat_mul.comp ha hb) (const 1))).to₂

open Primrec in
theorem total_prim : Primrec total :=
  list_foldr Primrec.id (const (0,0))
    (plus_prim.comp (snd.comp (fst.comp snd)) (snd.comp snd)).to₂

open Primrec in
theorem tagTest_prim (t : PR) :
    Primrec (fun z : ℕ × ℕ × List ℕ × List ℕ => tagTest t z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  have h₁ : Primrec (fun z : ℕ × ℕ × List ℕ × List ℕ =>
      (z.2.2.1.take z.2.1).map fun m => Nat.pair m z.1) :=
    list_map (list_take.comp (fst.comp snd) (fst.comp (snd.comp snd)))
      (Primrec₂.natPair.comp snd (fst.comp fst)).to₂
  have h₂ : Primrec (fun z : ℕ × ℕ × List ℕ × List ℕ => z.2.2.2.take z.2.1) :=
    list_take.comp (fst.comp snd) (snd.comp (snd.comp snd))
  exact (Primrec.nat_iff.mpr t.run_nat_primrec).comp
    (Primrec₂.natPair.comp (Primrec.encode.comp h₁) (Primrec.encode.comp h₂))

open Computable
variable {α : Type} [Primcodable α]

theorem val_lt_ar {a b : α → Frac} (ha : Computable a) (hb : Computable b) :
    Ar (fun _ x => val (a x) < val (b x)) := by
  simp_rw [val_lt]
  exact Ar.lt (Primrec.nat_mul.to_comp.comp (fst.comp ha) (succ.comp (snd.comp hb)))
    (Primrec.nat_mul.to_comp.comp (fst.comp hb) (succ.comp (snd.comp ha)))

theorem acceptsWord_ar (t : PR) {i n : α → ℕ} {d u : α → List ℕ}
    (hi : Computable i) (hn : Computable n) (hd : Computable d) (hu : Computable u) :
    Ar (fun _ x => acceptsWord t (i x) (n x) (d x) (u x)) := by
  unfold acceptsWord
  refine (Ar.eq (list_length.comp hu) hn).conj ?_
  apply Ar.ex
  refine (Ar.eq (list_length.comp snd) (hn.comp fst)).conj ?_
  apply Ar.conj
  · apply Ar.all
    exact (Ar.lt snd (hn.comp (fst.comp fst))).imp
      (Ar.le (fetch_comp.comp (snd.comp fst) snd) (fetch_comp.comp (hd.comp (fst.comp fst)) snd))
  · apply Ar.all
    have hh : Computable (fun z : (α × List ℕ) × ℕ =>
        (i z.1.1, z.2, u z.1.1, z.1.2)) :=
      (hi.comp (fst.comp fst)).pair (snd.pair ((hu.comp (fst.comp fst)).pair (snd.comp fst)))
    have ht := (tagTest_prim t).to_comp.comp hh
    exact (Ar.le snd (hn.comp (fst.comp fst))).imp (Ar.eq ht (const 0))

theorem nodup_ar {l : α → List Query} (hl : Computable l) :
    Ar (fun _ x => ((l x).map Prod.fst).Nodup) := by
  have hp : Primrec (fun s : List Query => s.map Prod.fst) :=
    Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂
  simp_rw [List.nodup_iff_getElem?_ne_getElem?]
  apply Ar.all
  apply Ar.all
  have h : Computable (fun z : (α × ℕ) × ℕ => (l z.1.1).map Prod.fst) :=
    hp.to_comp.comp (hl.comp (fst.comp fst))
  exact (Ar.lt (snd.comp fst) snd).imp ((Ar.lt snd (list_length.comp h)).imp
    (Ar.eq (list_getElem?.comp h (snd.comp fst)) (list_getElem?.comp h snd)).neg)

theorem certified_ar (t : PR) {O : RealVar → Query → Prop} (ho : Ar O)
    {i n : α → ℕ} {w : α → List ℕ} {d : α → Frac}
    (hi : Computable i) (hn : Computable n) (hw : Computable w) (hd : Computable d) :
    Ar (fun r x => certified (acceptsWord t (i x) (n x) (w x)) (O r) (d x)) := by
  unfold certified
  apply Ar.ex
  refine (nodup_ar snd).conj ?_
  refine (val_lt_ar (hd.comp fst) (total_prim.to_comp.comp snd)).conj ?_
  apply Ar.all
  refine (Ar.mem snd (snd.comp fst)).imp ?_
  exact (acceptsWord_ar t (hi.comp (fst.comp fst)) (hn.comp (fst.comp fst))
    (hw.comp (fst.comp fst)) (fst.comp snd)).conj (ho.sub snd)

theorem matrix_ar (t : PR) {O : RealVar → Query → Prop} (ho : Ar O) :
    Ar (fun r z => matrix t (O r) (tape 0 r) z) := by
  unfold matrix
  apply Ar.ex
  refine (val_lt_ar (snd.comp fst) snd).conj ?_
  apply Ar.all
  have h : Fn (fun r (p : ((ℕ × Frac) × Frac) × ℕ) =>
      (p.1.1.1, p.2, digits (tape 0 r) p.2, p.1.2)) :=
    (Fn.lift (fst.comp (fst.comp fst))).pair ((Fn.lift snd).pair
      (((word_fn (tape_fn 0)).sub snd).pair (Fn.lift (snd.comp fst))))
  exact h.subst (certified_ar t ho fst (fst.comp snd) (fst.comp (snd.comp snd))
    (snd.comp (snd.comp snd)))

end Law

open Law

/-- Uniform strict lower comparisons for an analytic family. The test supplied
by the law is used only on cylinders with their literal natural-number codes. -/
theorem proj_law_threshold {ν : Measure B} (hl : law ν) {P : B × ℕ → Prop}
    (h : proj (natTag id) P) :
    proj (fun t : ℕ × ℕ × ℕ => fun _ => Encodable.encode t)
      (fun t => (t.2.1 : ℝ≥0∞) / ((t.2.2 : ℝ≥0∞) + 1) < ν {y | P (y, t.1)}) := by
  let : IsProbabilityMeasure ν := hl.1
  obtain ⟨t, ht⟩ := h
  obtain ⟨O, ho, hs, hc⟩ := oracle_of_proj (P := truth ν) hl.2.1
  obtain ⟨Q, hQ, eq⟩ := MatrixCode.of_ar (matrix_ar t ho)
  have hp : proj (fun n : ℕ => fun _ => n) (fun n => ∃ w, Q (w, n)) := hQ.1.exists_real
  refine (hp.comp (Encodable.encode (α := ℕ × ℕ × ℕ))).congr (fun z => ?_)
  have e : {y | P (y, z.1)} = {y | ∃ w, accepts t (tagged z.1) y w} :=
    Set.ext fun y => ht (y, z.1)
  change (∃ w, Q (w, Encodable.encode z)) ↔ val z.2 < ν {y | P (y, z.1)}
  rw [e, projection_iff]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨tape 0 (bits w), matrix_mono ((eq w z).mp hw) (hs (bits w))⟩
  · rintro ⟨b, hb⟩
    obtain ⟨r, hr, hO⟩ := hc b
    obtain ⟨w, rfl⟩ := bits_surjective r
    refine ⟨w, (eq w z).mpr ?_⟩
    change Law.matrix t (O (bits w)) (tape 0 (bits w)) z
    rw [hr]
    exact matrix_mono hb hO

end IU923
