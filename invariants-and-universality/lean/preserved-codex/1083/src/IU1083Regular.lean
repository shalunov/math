import IU1083Brackets

/-! Construct arbitrarily tight ground brackets for every actual ground
code. Finite intersections suffice at countable joins by continuity
from above. All choices of child brackets come from the same model. -/
noncomputable section
namespace IU1083.FO.Boundary
open IU1082 IUActualGroundForcing ZFSet Represented Numbers Text IU1083.Bracket Counts Streams
open MeasureTheory PiNat
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped ENNReal
variable {M : Z}

theorem measurable (U : Z) : MeasurableSet (view U) := by
  have e : view U = ⋃ w : Word, ⋃ (_ : tag w ∈ U), wordCylinder w := by
    ext x
    rw [Set.mem_iUnion₂]
    simp only [exists_prop,view,Set.mem_ofPred_eq]
  rw [e]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    (isOpen_wordCylinder _).measurableSet

theorem overlap {a : Code} {U L : Z} {δ : ℝ≥0∞} (h : Cert M a L U)
    (k : price U + price L < 1 + δ) : fairHaar (view U ∩ view L) < δ := by
  have eq : view U ∪ view L = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    rcases Classical.em (x ∈ a.denote) with hx|hx
    · exact .inl ((IU1083.Bracket.sound h).1 hx)
    · exact .inr ((IU1083.Bracket.sound h).2 hx)
  rw [price_eq,price_eq,← measure_union_add_inter _ (measurable _),eq,measure_univ] at k
  exact (ENNReal.add_lt_add_iff_left ENNReal.one_ne_top).mp k

theorem upper_eq (u : ℕ → Z) : view (upper u) = ⋃ i, view (u i) := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨w,h,k⟩
    obtain ⟨v,hv,t⟩ := mem_sUnion.mp h
    obtain ⟨i,rfl⟩ := mem_range.mp hv
    exact ⟨i,w,t,k⟩
  · exact fun ⟨i,h⟩ => inside_sound (outer u i) h

theorem lower_eq (l : ℕ → Z) (n : ℕ) :
    view (lower l n) = ⋂ i < n, view (l i) := by
  ext x
  rw [Set.mem_iInter₂]
  constructor
  · rintro ⟨w,h,k⟩ i hi
    obtain ⟨t,ht,s,e,r⟩ := (mem_sep.mp h).2 i hi
    obtain rfl := tag_inj e
    exact ⟨t,ht,r.wordCylinder_subset k⟩
  · exact finite_sound (inner l n)

theorem series (k : ℕ) : (∑' i : ℕ, err (k+2+i)) < err k := by
  simp only [err,pow_add,ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
  rw [mul_assoc,pow_two,mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),mul_one]
  have h : (2⁻¹ : ℝ≥0∞) < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
  have g := ENNReal.mul_lt_mul_right (err_pos k).ne'
    (ENNReal.pow_ne_top (h.trans (by norm_num)).ne) h
  simpa [err] using g

theorem approximate (l u : ℕ → Z) (k : ℕ)
    (h : ∀ i, fairHaar (view (u i) ∩ view (l i)) < err (k+2+i)) :
    ∃ n, price (upper u) + price (lower l n) < 1 + err k := by
  let L n := view (lower l n)
  have mono : Antitone L := by
    intro i j hij x hx
    simp only [L,lower_eq,Set.mem_iInter] at hx ⊢
    exact fun a ha => hx a (ha.trans_le hij)
  have sub : view (upper u) ∩ (⋂ n, L n) ⊆ ⋃ i, view (u i) ∩ view (l i) := by
    rintro x ⟨hx,hx'⟩
    rw [upper_eq,Set.mem_iUnion] at hx
    obtain ⟨i,hi⟩ := hx
    have t := Set.mem_iInter.mp hx' (i+1)
    rw [show L (i+1) = _ from lower_eq l (i+1),Set.mem_iInter₂] at t
    exact Set.mem_iUnion.mpr ⟨i,hi,t i (Nat.lt_succ_self _)⟩
  have errlt : fairHaar (view (upper u) ∩ ⋂ n, L n) < err k :=
    lt_of_le_of_lt ((measure_mono sub).trans ((measure_iUnion_le _).trans
      (ENNReal.tsum_le_tsum fun i => (h i).le))) (series k)
  have main : fairHaar (view (upper u)) + fairHaar (⋂ n, L n) < 1 + err k := by
    have hm : MeasurableSet (⋂ n, L n) := MeasurableSet.iInter fun _ => measurable _
    rw [← measure_union_add_inter _ hm]
    exact ENNReal.add_lt_add_of_le_of_lt (measure_ne_top _ _)
      (by rw [← measure_univ (μ := fairHaar)]; exact measure_mono (Set.subset_univ _)) errlt
  rw [mono.measure_iInter (fun _ => (measurable _).nullMeasurableSet)
    ⟨0,measure_ne_top _ _⟩,ENNReal.add_iInf,iInf_lt_iff] at main
  simpa only [price_eq,L] using main

def leafOpen (i : ℕ) (c : Bool) := words.sep fun w =>
  ∃ v : Word, tag v = w ∧ ∃ h : i < v.length, v[i] = c

theorem leaf_view (i : ℕ) (c : Bool) : view (leafOpen i c) = {x : Cantor | x i = c} := by
  ext x
  constructor
  · rintro ⟨w,h,hx⟩
    obtain ⟨_,v,e,hi,t⟩ := mem_sep.mp h
    obtain rfl := tag_inj e
    exact (mem_wordCylinder_iff.mp hx i hi).trans t
  · intro h
    have hi : i < (first x (i+1)).length := by rw [size_first]; omega
    have t := starts x (i+1)
    exact ⟨_,mem_sep.mpr ⟨tag_mem _,_,rfl,hi,(mem_wordCylinder_iff.mp t i hi).symm.trans h⟩,t⟩

theorem leaf_mem (c : Bool) : ∀ᶠ M in finiteZFC, ∀ i, leafOpen i c ∈ M := by
  have d : Represented (fun M (e : Env 2) => ∃ j ∈ M, Length (e 0) j ∧ e 1 ∈ j ∧
      (if c then Digit (e 0) (e 1) else ¬ Digit (e 0) (e 1))) := by
    apply Represented.some
    apply both
    · apply length_def
    apply both
    · apply member
    cases c
    · apply no
      apply digit_def
    · apply digit_def
  filter_upwards [basic,words_mem,d.sep] with M b hw s i
  convert s _ (nilIn.push (natural b i)) _ hw using 1
  apply ZFSet.ext
  intro w
  rw [leafOpen,mem_sep,mem_sep]
  refine and_congr_right fun _ => ?_
  change _ ↔ ∃ j ∈ M, Length w j ∧ nat i ∈ j ∧ (if c then Digit w (nat i) else ¬Digit w (nat i))
  constructor
  · rintro ⟨v,rfl,h,e⟩
    refine ⟨_,natural b _,(length_tag v _).mpr rfl,nat_lt.mpr h,?_⟩
    rw [digit_iff v h,e]
    cases c <;> simp
  · rintro ⟨_,_,⟨v,rfl,rfl⟩,h,e⟩
    have k := nat_lt.mp h
    rw [digit_iff v k] at e
    exact ⟨v,rfl,k,by cases c <;> simpa using e⟩

theorem bit_near : ∀ᶠ M in finiteZFC, ∀ i k, Near M (.bit i) k := by
  filter_upwards [basic,leaf_mem false,leaf_mem true] with M b l u i k
  refine ⟨_,l i,_,u i,?_,?_⟩
  · have v : Valid M ∅ := fun z hz => (notMem_empty z hz).elim
    apply extend b b.empty v (natural b i) (l i) (u i)
    refine .inl ⟨⟨i,rfl⟩,(leaf_iff b i).mpr ?_⟩
    intro w h
    apply own
    cases e : w[i] <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
      exact mem_sep.mpr ⟨tag_mem _,_,rfl,h,e⟩
  · have eq : view (leafOpen i false) = (view (leafOpen i true))ᶜ := by
      rw [leaf_view,leaf_view]
      ext x
      simp
    rw [price_eq,price_eq,eq,measure_add_measure_compl (measurable _),measure_univ]
    exact ENNReal.lt_add_right ENNReal.one_ne_top (err_pos k).ne'

theorem near : ∀ᶠ M in finiteZFC, ∀ a : Code, a.raw ∈ M → ∀ k, Near M a k := by
  filter_upwards [basic,bit_near,child_brackets,lower_mem,upper_mem,join] with M b t c l u j a
  induction a with
  | bit i => exact fun _ => t i
  | neg a ih =>
    intro ha k
    have hx : a.raw ∈ M := (components b.trans (Numbers.singleton b ha)
      (mem_singleton.mpr (rfl : pair (nat 0) a.raw = _))).2
    obtain ⟨L,hL,U,hU,g,r⟩ := ih hx k
    exact ⟨_,hU,_,hL,complement b hx hL hU g,by rwa [add_comm]⟩
  | join a ih =>
    intro ha k
    have hg : graph (fun i => (a i).raw) ∈ M :=
      (components b.trans (Numbers.singleton b ha) (mem_singleton.mpr
        (rfl : pair (nat 1) (graph fun i => (a i).raw) = _))).2
    obtain ⟨v,w,hv,hw,p⟩ := c a (k+2) hg fun i => ih i (graph_value b hg i) _
    obtain ⟨m,e⟩ := approximate v w k fun i => overlap (sound b (a i) (p i).1) (p i).2
    exact ⟨_,l v hv m,_,u w hw,j a v w _ _ m ha hv hw (l v hv m) (u w hw)
      (fun i => (p i).1) (outer w) (inner v m),e⟩

theorem regular : ∀ᶠ M in finiteZFC, Regular M := by
  filter_upwards [basic,near] with M b k a ha ε he
  obtain ⟨m,hm⟩ := err_small he
  obtain ⟨L,hl,U,hu,t,r⟩ := k a ha m
  exact ⟨L,hl,U,hu,sound b a t,r.trans (ENNReal.add_lt_add_left ENNReal.one_ne_top hm)⟩

theorem exact_price : ∀ᶠ M in finiteZFC, ∀ a : Code, a.raw ∈ M → ∀ q : ℝ≥0∞,
    Small M a q ↔ fairHaar a.denote < q := by
  filter_upwards [regular] with M h _ ha q
  exact small_iff h ha q

end IU1083.FO.Boundary
