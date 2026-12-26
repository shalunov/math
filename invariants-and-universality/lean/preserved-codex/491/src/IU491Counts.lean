import IU491History

/-! Fair cylinder counts and first-order strict measure comparisons. -/
namespace InvariantsUniversality.JPCube.Effective
open Set MeasureTheory Filter Topology JP491EffectiveSeparation Computable
open scoped ENNReal

noncomputable def eps (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ n

theorem eps_pos (n : ℕ) : 0 < eps n := by
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by simp)))

theorem eps_half (n : ℕ) : eps (n+1) + eps (n+1) = eps n := by
  simp only [eps, pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

theorem eps_lim : Tendsto eps atTop (𝓝 0) :=
  ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.mpr (by norm_num))

theorem slack {a b : ℝ≥0∞} (h : a < b) : ∃ n, a + eps n < b := by
  have h' : a + 0 < b := by simpa
  exact ((tendsto_const_nhds.add eps_lim).eventually (gt_mem_nhds h')).exists

theorem flip_measure (S : Finset ℕ) {U : Space} (ho : MeasurableSet U) :
    fairHaar (flip S ⁻¹' U) = fairHaar U := by
  rw [← Measure.map_apply (continuous_flip S).measurable ho]
  have e : flip S = fun x : Cantor => fun i => if decide (i ∈ S) then !x i else x i := by
    funext x i
    simp [flip]
  rw [e, fairHaar_translate]

theorem mem_snoc (x : Cantor) (w : W) (b : Bool) :
    x ∈ cyl (w ++ [b]) ↔ x ∈ cyl w ∧ x w.length = b := by
  constructor
  · intro h
    refine ⟨cylAnti (List.prefix_append _ _) h, ?_⟩
    simpa using PiNat.mem_cylinder_iff.mp h w.length (by simp)
  · rintro ⟨h,e⟩ i hi
    simp only [List.length_append, List.length_cons, List.length_nil] at hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | rfl
    · simpa only [List.getElem?_append_left hl] using PiNat.mem_cylinder_iff.mp h i hl
    · simpa using e

theorem cyl_split (w : W) : cyl w = cyl (w ++ [false]) ∪ cyl (w ++ [true]) := by
  ext x
  rw [mem_union, mem_snoc, mem_snoc]
  cases x w.length <;> simp

theorem cyl_disjoint (w : W) : Disjoint (cyl (w ++ [false])) (cyl (w ++ [true])) := by
  exact disjoint_left.mpr fun x h g =>
    Bool.false_ne_true (((mem_snoc x w false).mp h).2.symm.trans ((mem_snoc x w true).mp g).2)

theorem cyl_mass (w : W) : fairHaar (cyl w) = eps w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [cyl, eps]
  | append_singleton w b ih =>
    have eq : flip {w.length} ⁻¹' cyl (w ++ [true]) = cyl (w ++ [false]) := by
      ext x
      have same : flip {w.length} x ∈ cyl w ↔ x ∈ cyl w := by
        simp only [cyl, PiNat.mem_cylinder_iff]
        exact forall_congr' fun i => forall_congr' fun hi => by simp [flip, hi.ne]
      rw [mem_preimage, mem_snoc, mem_snoc, same]
      simp [flip]
    have he := flip_measure {w.length} (cylOpen (w ++ [true])).measurableSet
    rw [eq] at he
    have add := measure_union (μ := fairHaar) (cyl_disjoint w)
      (cylOpen (w ++ [true])).measurableSet
    rw [← cyl_split, ih, he, ← mul_two] at add
    have m : fairHaar (cyl (w ++ [true])) = eps w.length * 2⁻¹ := by
      rw [add, ENNReal.mul_inv_cancel_right (by simp) (by simp)]
    cases b <;> simp only [List.length_append, List.length_cons, List.length_nil, he, m, eps, pow_succ]

theorem same_word {x : Cantor} {w v : W} (hw : x ∈ cyl w) (hv : x ∈ cyl v)
    (h : w.length = v.length) : w = v := by
  have e : w = word x w.length := (pref_of_mem hw le_rfl).eq_of_length (by simp [word])
  exact e.trans ((pref_of_mem hv h.ge).eq_of_length (by simp [word,h])).symm

theorem blocks_mass (s : Finset W) (n : ℕ) (len : ∀ w ∈ s, w.length = n) :
    fairHaar (⋃ w ∈ s, cyl w) = s.card * eps n := by
  have hd : (s : Set W).PairwiseDisjoint cyl := by
    intro u hu v hv ne
    exact disjoint_left.mpr fun _ h g => ne (same_word h g ((len _ hu).trans (len _ hv).symm))
  rw [measure_biUnion_finset hd (fun w _ => (cylOpen w).measurableSet)]
  calc
    _ = ∑ _w ∈ s, eps n := Finset.sum_congr rfl fun w hw => by rw [cyl_mass, len w hw]
    _ = _ := by simp

theorem finite_level (U : Space) (n : ℕ) : {w : W | w.length = n ∧ cyl w ⊆ U}.Finite := by
  apply (Set.finite_range (@List.Vector.toList Bool n)).subset
  exact fun w hw => ⟨⟨w,hw.1⟩, rfl⟩

noncomputable def level (U : Space) (n : ℕ) : Space :=
  ⋃ w ∈ (finite_level U n).toFinset, cyl w

theorem level_iff {x : Cantor} {U : Space} {n : ℕ} :
    x ∈ level U n ↔ cyl (word x n) ⊆ U := by
  simp only [level, mem_iUnion, Set.Finite.mem_toFinset, mem_ofPred_eq]
  constructor
  · rintro ⟨w, ⟨hl,h⟩, hx⟩
    rwa [same_word (memWord x n) hx (by simp [word,hl])]
  · exact fun h => ⟨_, ⟨by simp [word],h⟩, memWord x n⟩

theorem level_mono (U : Space) : Monotone (level U) := by
  intro n m h x hx
  rw [level_iff, cylWord] at hx ⊢
  exact (PiNat.cylinder_anti x h).trans hx

theorem level_sup {U : Space} (ho : IsOpen U) : ⋃ n, level U n = U := by
  ext x
  simp only [mem_iUnion, level_iff, cylWord]
  exact ⟨fun ⟨_, h⟩ => h (PiNat.self_mem_cylinder _ _), fun hx => by
    obtain ⟨n, _, h⟩ := exists_prefix ho hx 0
    exact ⟨n,h⟩⟩

theorem measure_bound {U : Space} (ho : IsOpen U) (a b : ℝ≥0∞) :
    fairHaar U + a ≤ b ↔ ∀ (n : ℕ) (l : List W), l.Nodup →
      (∀ w ∈ l, w.length = n ∧ cyl w ⊆ U) → l.length * eps n + a ≤ b := by
  constructor
  · intro h n l hn hl
    have e (w) (hw : w ∈ l.toFinset) := hl w (List.mem_toFinset.mp hw)
    have hu : (⋃ w ∈ l.toFinset, cyl w) ⊆ U :=
      iUnion₂_subset fun w hw => (e w hw).2
    rw [← List.toFinset_card_of_nodup hn, ← blocks_mass _ n (fun w hw => (e w hw).1)]
    exact (add_le_add_left (measure_mono hu) _).trans h
  · intro h
    have eq : fairHaar U = ⨆ n, fairHaar (level U n) := by
      rw [← (level_mono U).measure_iUnion, level_sup ho]
    rw [eq, ENNReal.iSup_add]
    refine iSup_le fun n => ?_
    let s := (finite_level U n).toFinset
    have mem (w) (hw : w ∈ s) : w.length = n ∧ cyl w ⊆ U :=
      (finite_level U n).mem_toFinset.mp hw
    have bound := h n s.toList s.nodup_toList fun w hw => mem w (Finset.mem_toList.mp hw)
    rw [Finset.length_toList] at bound
    rwa [level, blocks_mass _ n (fun w hw => (mem w hw).1)]

def compareNat (l n a k m j : ℕ) : Prop :=
  let d := n + k + m + j
  l * 2^(d-n) + (a * 2^(d-k) + 2^(d-m)) ≤ 2^(d-j)

theorem eps_scale (n d : ℕ) (h : n ≤ d) :
    eps n * 2^d = (2 : ℝ≥0∞)^(d-n) := by
  unfold eps
  conv => lhs; rhs; rw [← Nat.add_sub_of_le h, pow_add]
  rw [← mul_assoc, ← ENNReal.inv_pow, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

theorem compare_iff (l n a k m j : ℕ) :
    l * eps n + (a * eps k + eps m) ≤ eps j ↔ compareNat l n a k m j := by
  let d := n+k+m+j
  rw [← ENNReal.mul_le_mul_iff_left (c := 2^d) (by simp) (by simp),
    add_mul, add_mul, mul_assoc, mul_assoc (a : ℝ≥0∞),
    eps_scale n d (by unfold d; omega), eps_scale k d (by unfold d; omega),
    eps_scale m d (by unfold d; omega), eps_scale j d (by unfold d; omega)]
  unfold compareNat
  norm_cast

theorem pow2 : Computable (fun n : ℕ => 2^n : ℕ → ℕ) := by
  let s (n : ℕ) (p : ℕ × ℕ) := p.2 * 2
  have h : Computable₂ s := (Primrec.nat_mul.to_comp.comp (snd.comp snd) (const 2)).to₂
  refine (Computable.nat_rec Computable.id (const 1) h).of_eq ?_
  intro n
  change Nat.rec (motive := fun _ => ℕ) 1 (fun _ b => b*2) n = 2^n
  induction n with
  | zero => rfl
  | succ n ih => simp [ih,pow_succ]

variable {α : Type} [Primcodable α]

theorem Ar.compare {l n a k m j : α → ℕ}
    (hl : Computable l) (hn : Computable n) (ha : Computable a)
    (hk : Computable k) (hm : Computable m) (hj : Computable j) :
    Ar (fun _ x => compareNat (l x) (n x) (a x) (k x) (m x) (j x)) := by
  have d := Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp hn hk) hm) hj
  have p {f : α → ℕ} (h : Computable f) := pow2.comp (Primrec.nat_sub.to_comp.comp d h)
  exact Ar.le (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp hl (p hn))
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp ha (p hk)) (p hm))) (p hj)

theorem Ar.nodup {l : α → List W} (hl : Computable l) :
    Ar (fun _ x => (l x).Nodup) := by
  simp_rw [List.nodup_iff_getElem?_ne_getElem?]
  apply Ar.all
  apply Ar.all
  have h : Computable (fun z : (α × ℕ) × ℕ => l z.1.1) := hl.comp (fst.comp fst)
  exact (Ar.lt (snd.comp fst) snd).imp ((Ar.lt snd (list_length.comp h)).imp
    (Ar.eq (list_getElem?.comp h (snd.comp fst)) (list_getElem?.comp h snd)).neg)

theorem strict_iff (U : Space) (ho : IsOpen U) (a k j : ℕ) :
    fairHaar U + a * eps k < eps j ↔ ∃ m, ∀ (n : ℕ) (l : List W), l.Nodup →
      (∀ w ∈ l, w.length = n ∧ cyl w ⊆ U) → compareNat l.length n a k m j := by
  simp_rw [← compare_iff, ← measure_bound ho, ← add_assoc]
  constructor
  · intro h
    obtain ⟨n,hn⟩ := slack h
    exact ⟨n, hn.le⟩
  · rintro ⟨m,hm⟩
    have h := hm.trans_lt (show eps j < ∞ from ENNReal.pow_lt_top (ENNReal.inv_lt_top.mpr (by simp)))
    have e := (ENNReal.add_lt_top.mp h).1.ne
    exact lt_of_lt_of_le (by simpa using ENNReal.add_lt_add_left e (eps_pos m)) hm

namespace AO
variable {U : RealVar → α → Space}
theorem strict (h : AO U) {a k j : α → ℕ}
    (ha : Computable a) (hk : Computable k) (hj : Computable j) :
    Ar (fun r x => fairHaar (U r x) + a x * eps (k x) < eps (j x)) := by
  refine Ar.equiv (p := fun r x => ∃ m, ∀ (n : ℕ) (l : List W), l.Nodup →
    (∀ w ∈ l, w.length = n ∧ JP491EffectiveSeparation.cyl w ⊆ U r x) →
    compareNat l.length n (a x) (k x) m (j x)) ?_
    (fun r x => (strict_iff _ (h.op r x) _ _ _).symm)
  apply Ar.ex
  apply Ar.all
  apply Ar.all
  refine (Ar.nodup snd).imp ?_
  have base : Computable (fun t : ((α × ℕ) × ℕ) × List W => t.1.1.1) :=
    fst.comp (fst.comp fst)
  apply Ar.imp
  · apply Ar.all
    exact (Ar.mem snd (snd.comp fst)).imp
      ((Ar.eq (list_length.comp snd) (snd.comp (fst.comp fst))).conj
        (h.cov.sub ((base.comp fst).pair snd)))
  · exact Ar.compare (list_length.comp snd) (snd.comp fst) (ha.comp base) (hk.comp base)
      (snd.comp (fst.comp fst)) (hj.comp base)

theorem small (h : AO U) {j : α → ℕ} (hj : Computable j) :
    Ar (fun r x => fairHaar (U r x) < eps (j x)) :=
  (h.strict (const 0) (const 0) hj).equiv fun _ _ => by simp

theorem large (h : AO U) {k : α → ℕ} (hk : Computable k) :
    Ar (fun r x => eps (k x) < fairHaar (U r x)ᶜ) := by
  refine (h.strict (const 1) hk (const 0)).equiv ?_
  intro r x
  rw [Nat.cast_one, one_mul, ← ENNReal.add_lt_add_iff_left (measure_ne_top fairHaar (U r x))
    (b := eps (k x)) (c := fairHaar (U r x)ᶜ), measure_add_measure_compl (h.op r x).measurableSet]
  simp [eps]

theorem positive (h : AO U) : Ar (fun r x => 0 < fairHaar (U r x)ᶜ) := by
  refine (h.strict (const 0) (const 0) (const 0)).equiv ?_
  intro r x
  rw [Nat.cast_zero, zero_mul, ← ENNReal.add_lt_add_iff_left (measure_ne_top fairHaar (U r x))
    (b := 0) (c := fairHaar (U r x)ᶜ), measure_add_measure_compl (h.op r x).measurableSet]
  simp [eps]

end AO
end InvariantsUniversality.JPCube.Effective
