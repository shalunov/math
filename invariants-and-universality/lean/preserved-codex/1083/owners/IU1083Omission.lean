import IU1083Mass

/-! A ground-coded dense Gδ with null preimage under a prescribed ground
Borel map. No atomlessness hypothesis on its distribution is needed. -/
noncomputable section
namespace IU1083

open IU1082 IUActualGroundForcing ZFSet MeasureTheory PiNat
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical

variable {M N : Z} {c d : Cantor}

open scoped ENNReal Topology
open Filter

def spike (s : Word) (n : ℕ) := s ++ (List.replicate n true ++ [false])

theorem spikes (s : Word) {i j : ℕ} (h : i < j) :
    Disjoint (wordCylinder (spike s i)) (wordCylinder (spike s j)) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  have a := mem_wordCylinder_iff.mp hi (s.length+i) (by simp [spike])
  have b := mem_wordCylinder_iff.mp hj (s.length+i) (by simp [spike]; omega)
  simp [spike,List.getElem_append_right,List.getElem_append_left,h] at a b
  simp [a] at b

theorem small_extension {f : Cantor → Cantor} (hf : Measurable f)
    (s : Word) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ t : Word, s <+: t ∧ fairHaar (f ⁻¹' wordCylinder t) < ε := by
  let U n := f ⁻¹' wordCylinder (spike s n)
  have hm (n) : MeasurableSet (U n) := hf (isOpen_wordCylinder _).measurableSet
  have dis : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    have d : Disjoint (wordCylinder (spike s i)) (wordCylinder (spike s j)) :=
      (lt_or_gt_of_ne hij).elim (spikes s) (fun h => (spikes s h).symm)
    exact d.preimage f
  have fin : (∑' n, fairHaar (U n)) ≠ ⊤ := by
    rw [← measure_iUnion dis hm]; exact measure_ne_top _ _
  obtain ⟨n,hn⟩ := ((ENNReal.tendsto_atTop_zero_of_tsum_ne_top fin).eventually
    (gt_mem_nhds he)).exists
  exact ⟨spike s n,⟨_,rfl⟩,hn⟩

def cylinderCode (s : Word) : Code :=
  .neg (.join fun i => if h : i < s.length then
    (if s[i] then .neg (.bit i) else .bit i) else Code.empty)

theorem cylinder_denote (s : Word) : (cylinderCode s).denote = wordCylinder s := by
  ext x
  rw [cylinderCode,Code.denote,Code.denote,Set.mem_compl_iff,Set.mem_iUnion,mem_wordCylinder_iff]
  constructor
  · intro h i hi
    have k := fun e => h ⟨i,e⟩
    cases he : s[i] <;> simp [hi,he,Code.denote] at k ⊢ <;> exact k
  · rintro h ⟨i,hi⟩
    by_cases e : i < s.length
    · cases he : s[i] <;> simp [e,h i e,he,Code.denote] at hi
    · simp [e,Code.denote_empty] at hi

def wordAt (i : ℕ) : Word := (Encodable.decode (α := Word) i).getD []

theorem wordAt_encode (s : Word) : wordAt (Encodable.encode s) = s := by
  simp [wordAt,Encodable.encodek]

def rate (n i : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞)^n * (2⁻¹ : ℝ≥0∞)^i

def pool (M : Z) (a : ℕ → Code) : Z :=
  pairSep (fun p r => ∃ n i : ℕ, p = pair (nat n) (nat i) ∧
    ∃ s : Word, r = tag s ∧ wordAt i <+: s ∧
      Bracket.Small M ((cylinderCode s).pullBit a) (rate n i)) (prod ZFSet.omega ZFSet.omega) words

theorem pool_iff (a : ℕ → Code) (n i : ℕ) (r : Z) :
    pair (pair (nat n) (nat i)) r ∈ pool M a ↔
      ∃ s : Word, r = tag s ∧ wordAt i <+: s ∧
        Bracket.Small M ((cylinderCode s).pullBit a) (rate n i) := by
  rw [pool,mem_pairSep]
  constructor
  · rintro ⟨_,_,_,_,h,u,v,rfl,e⟩
    obtain ⟨k,rfl⟩ := pair_inj.mp h
    obtain ⟨k₁,k₂⟩ := pair_inj.mp k
    rwa [nat_injective k₁,nat_injective k₂]
  · rintro ⟨s,rfl,h,k⟩
    exact ⟨_,pair_mem_prod.mpr ⟨nat_omega n,nat_omega i⟩,_,tag_mem s,rfl,n,i,rfl,s,rfl,h,k⟩

def matrix (w : ℕ → ℕ → Word) := graph fun n => graph fun i => tag (w n i)
def row (w : ℕ → Word) := ZFSet.range fun i => tag (w i)

/-- Fixed separation, arithmetic and replacement instances. The pool is
defined by certificate syntax, not the measure of a Borel denotation. -/
structure Codes (M : Z) : Prop where
  regular : Bracket.Regular M
  candidates : ∀ a : ℕ → Code, graph (fun i => (a i).raw) ∈ M → pool M a ∈ M
  cylinder : ∀ s, (cylinderCode s).raw ∈ M
  convert : ∀ w, matrix w ∈ M →
    graph (fun n => graph fun i => (cylinderCode (w n i)).raw) ∈ M
  image : ∀ w, matrix w ∈ M → ∀ n, row (w n) ∈ M

theorem pull_denote (a : ℕ → Code) (b : Code) :
    (b.pullBit a).denote = evaluate a ⁻¹' b.denote :=
  Code.denote_pullBit (by intros; simp [evaluate]) b

theorem select (H : CTM M) (A : Codes M) (a : ℕ → Code)
    (ha : graph (fun i => (a i).raw) ∈ M) :
    ∃ w, matrix w ∈ M ∧ ∀ n i, wordAt i <+: w n i ∧
      fairHaar (evaluate a ⁻¹' wordCylinder (w n i)) < rate n i := by
  have test (n i : ℕ) (s : Word) :
      Bracket.Small M ((cylinderCode s).pullBit a) (rate n i) ↔
        fairHaar (evaluate a ⁻¹' wordCylinder s) < rate n i := by
    rw [Bracket.small_iff A.regular (H.symmetry.code_pull H.random ha (A.cylinder s)),
      pull_denote,cylinder_denote]
  obtain ⟨g,hg,eg⟩ := H.choice (pool M a) (A.candidates a ha) (by
    intro n i
    obtain ⟨s,hs,k⟩ := small_extension (evaluate_measurable a) (wordAt i)
      (show 0 < rate n i by
        have p : 0 < (2⁻¹ : ℝ≥0∞) := ENNReal.inv_pos.mpr (by norm_num)
        exact pos_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero n p.ne') (pow_ne_zero i p.ne')))
    exact ⟨_,(pool_iff ..).mpr ⟨s,rfl,hs,(test ..).mpr k⟩⟩)
  choose w hw using fun n i => (pool_iff ..).mp (eg n i)
  have eq : g = fun n i => tag (w n i) := funext fun n => funext fun i => (hw n i).1
  rw [eq] at hg
  exact ⟨w,hg,fun n i => ⟨(hw n i).2.1,(test ..).mp (hw n i).2.2⟩⟩

def denseG (w : ℕ → ℕ → Word) : Code :=
  .neg (.join fun n => .neg (.join fun i => cylinderCode (w n i)))

theorem mem_denseG (w : ℕ → ℕ → Word) (x : Cantor) :
    x ∈ (denseG w).denote ↔ ∀ n, ∃ i, x ∈ wordCylinder (w n i) := by
  simp [denseG,Code.denote,cylinder_denote]

theorem ground_denseG (H : CTM M) (A : Codes M) {w} (hw : matrix w ∈ M) :
    (denseG w).raw ∈ M :=
  H.random.base.pair (H.random.nat_mem 0) (H.random.base.pair (H.random.nat_mem 1)
    (H.tag _ (H.random.nat_mem 0) _ (H.tag _ (H.random.nat_mem 1) _ (A.convert w hw))))

theorem null_denseG (w : ℕ → ℕ → Word) (f : Cantor → Cantor)
    (h : ∀ n i, fairHaar (f ⁻¹' wordCylinder (w n i)) < rate n i) :
    fairHaar (f ⁻¹' (denseG w).denote) = 0 := by
  have step (n : ℕ) : fairHaar (f ⁻¹' (denseG w).denote) ≤ (2⁻¹ : ℝ≥0∞)^n * 2 := by
    calc
      _ ≤ fairHaar (⋃ i, f ⁻¹' wordCylinder (w n i)) := measure_mono (by
        intro x hx
        exact Set.mem_iUnion.mpr ((mem_denseG w _).mp hx n))
      _ ≤ ∑' i, fairHaar (f ⁻¹' wordCylinder (w n i)) := measure_iUnion_le _
      _ ≤ ∑' i, rate n i := ENNReal.tsum_le_tsum fun i => (h n i).le
      _ = _ := by simp [rate,ENNReal.tsum_mul_left]
  have t := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (2⁻¹ : ℝ≥0∞) < 1 from ENNReal.inv_lt_one.mpr (by norm_num))
  have k := t.add t
  rw [zero_add] at k
  simp_rw [mul_two] at step
  exact le_bot_iff.mp (ge_of_tendsto k (Eventually.of_forall step))

theorem residual_denseG (w : ℕ → ℕ → Word) (h : ∀ n i, wordAt i <+: w n i) :
    IsGδ (denseG w).denote ∧ (denseG w).denote ∈ residual Cantor := by
  let U n := ⋃ i, wordCylinder (w n i)
  have ho (n) : IsOpen (U n) := isOpen_iUnion fun i => isOpen_wordCylinder _
  have hd (n) : Dense (U n) := by
    apply dense_iff_inter_open.mpr
    rintro V hv ⟨x,hx⟩
    obtain ⟨s,_,hs⟩ := exists_wordCylinder_subset_of_mem_nhds (hv.mem_nhds hx)
    let i := Encodable.encode s
    have hsi : s <+: w n i := by simpa [i,wordAt_encode] using h n i
    obtain ⟨y,hy⟩ := wordCylinder_nonempty (w n i)
    exact ⟨y,hs (hsi.wordCylinder_subset hy),Set.mem_iUnion.mpr ⟨i,hy⟩⟩
  have e : (denseG w).denote = ⋂ n, U n := by
    ext x
    simp only [mem_denseG,Set.mem_iInter,U,Set.mem_iUnion]
  rw [e]
  have g := IsGδ.iInter_of_isOpen ho
  exact ⟨g,mem_residual.mpr ⟨_,Set.Subset.rfl,g,dense_iInter_of_isOpen ho hd⟩⟩

theorem residual_null (H : CTM M) (A : Codes M) (a : ℕ → Code)
    (ha : graph (fun i => (a i).raw) ∈ M) :
    ∃ b : Code, b.raw ∈ M ∧ IsGδ b.denote ∧ b.denote ∈ residual Cantor ∧
      fairHaar (evaluate a ⁻¹' b.denote) = 0 ∧ ∀ c, Cohen M c → c ∈ b.denote := by
  obtain ⟨w,hw,k⟩ := select H A a ha
  have t := residual_denseG w (fun n i => (k n i).1)
  refine ⟨_,ground_denseG H A hw,t.1,t.2,null_denseG w _ (fun n i => (k n i).2),?_⟩
  intro c hc
  have hc' : c ∈ (denseG w).denote := by
    apply (mem_denseG w c).mpr
    intro n
    obtain ⟨t,ht,h⟩ := hc _ (A.image w hw n)
      (by intro z hz; obtain ⟨i,rfl⟩ := mem_range.mp hz; exact tag_mem _)
      (by
        intro s
        let i := Encodable.encode s
        exact ⟨w n i,by simpa [i,wordAt_encode] using (k n i).1,mem_range.mpr ⟨i,rfl⟩⟩)
    obtain ⟨i,e⟩ := mem_range.mp h
    exact ⟨i,tag_inj e ▸ ht⟩
  exact hc'

theorem avoid (H : CTM M) (A : Codes M) (hc : Cohen M c) (a : ℕ → Code)
    (ha : graph (fun i => (a i).raw) ∈ M) {x : Cantor} (hx : x ∈ R M) :
    evaluate a x ≠ c := by
  obtain ⟨b,hb,_,_,hn,h⟩ := residual_null H A a ha
  have hv := hx _ (H.symmetry.code_pull H.random ha hb)
  rw [pull_denote] at hv
  intro e
  exact hv hn (show evaluate a x ∈ b.denote by rw [e]; exact h _ hc)

theorem omitted (H : CTM M) (A : Codes M) (hc : Cohen M c) :
    ∀ x ∈ R M, real c ∉ H.random.ext x := by
  intro x hx h
  obtain ⟨τ,hτ,hn,e⟩ := (mem_extension _ _ _).mp h
  obtain ⟨a,ha,_,k⟩ := H.real_name hτ hn
  exact avoid H A hc a ha hx (k x hx c e)

theorem obstruct (H : CTM M) (K : CTM N) (A : Codes M) (hc : Cohen M c)
    (h : real c ∈ N) : Obstruction K.random H.random := by
  have hn := no_weak_reduction K H c h (omitted H A hc)
  refine ⟨hn,?_⟩
  rintro ⟨f,hf,he⟩
  apply hn
  refine ⟨f,hf,fun y => ?_,fun x z => (he x z).mp⟩
  by_cases hy : ∃ z, f z = y
  · obtain ⟨z,rfl⟩ := hy
    refine ((K.random.E_countable K.models z).preimage Subtype.val_injective).mono ?_
    intro x hx
    exact (he z x).mpr ⟨(f z).property,(f x).property,by rw [show f x = f z from hx]⟩
  · exact Set.countable_empty.mono fun x hx => (hy ⟨x,hx⟩).elim

end IU1083
