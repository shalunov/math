import IU482Harmonic
import IU482PrintedHighTargets
import Mathlib.Analysis.PSeries
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.Real.Cardinality

/-!
Components for the ternary harmonic quotient problem, §6.4.2.

The compact block construction is unconditional for continuous reductions.
The lift uses determinacy of a specific countable-move game. The readout
takes individual frequency limits. There is no internal ZF + AD
interpretation or Abel summation theorem in this file.
-/

/-! ## Finite harmonic bands -/

open Set Filter Topology
open InvariantsUniversality.Chapter4.HighTargets

namespace InvariantsUniversality.Chapter6.CM202
noncomputable section

abbrev C := ℕ → Bool

def wt (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
def err (i : ℕ) : ℝ := (1/2 : ℝ) ^ (i + 2)
def toll (x y : C) (i : ℕ) : ℝ := if x i ≠ y i then wt i else 0
def band (x y : C) (a b : ℕ) : ℝ := ∑ i ∈ Finset.Ico a b, toll x y i

theorem wt_pos (i : ℕ) : 0 < wt i := by unfold wt; positivity
theorem err_pos (i : ℕ) : 0 < err i := by unfold err; positivity

theorem toll_nn (x y : C) (i : ℕ) : 0 ≤ toll x y i := by
  unfold toll
  split
  · exact (wt_pos i).le
  · exact le_rfl

theorem band_nn (x y : C) (a b : ℕ) : 0 ≤ band x y a b :=
  Finset.sum_nonneg fun i _ => toll_nn x y i

theorem band_comm (x y : C) (a b : ℕ) : band x y a b = band y x a b := by
  simp only [band, toll, ne_comm]

theorem band_triangle (x y z : C) (a b : ℕ) :
    band x z a b ≤ band x y a b + band y z a b := by
  unfold band
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : x i = y i
  · simp [toll, h]
  by_cases e : x i = z i
  · rw [show toll x z i = 0 by simp [toll, e]]
    exact add_nonneg (toll_nn _ _ _) (toll_nn _ _ _)
  rw [show toll x z i = toll x y i by simp [toll,e,h]]
  exact le_add_of_nonneg_right (toll_nn _ _ _)

theorem band_mono (x y : C) {a b c d : ℕ} (ha : a ≤ b) (hd : c ≤ d) :
    band x y b c ≤ band x y a d :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico ha hd)
    fun i _ _ => toll_nn x y i

def Same (a : ℕ) (x y : C) : Prop := ∀ i < a, x i = y i

theorem band_same {a b : ℕ} {x y u v : C} (h : Same b x u) (k : Same b y v) :
    band x y a b = band u v a b := by
  apply Finset.sum_congr rfl
  intro i hi
  have ih := (Finset.mem_Ico.mp hi).2
  simp only [toll, h i ih, k i ih]

theorem band_continuous {Z : Type} [TopologicalSpace Z] {f g : Z → C}
    (hf : Continuous f) (hg : Continuous g) (a b : ℕ) :
    Continuous fun z => band (f z) (g z) a b := by
  apply continuous_finsetSum
  intro i _
  exact (realTerm_continuous i).comp (hf.prodMk hg)

theorem harm_iff (x y : C) : harmonic.r x y ↔ Summable (toll x y) :=
  harmonic_iff_summable x y

theorem harm_eventual {x y : C} (h : ∀ᶠ i in atTop, x i = y i) : harmonic.r x y := by
  apply (harm_iff x y).mpr
  apply (summable_zero : Summable (fun _ : ℕ => (0 : ℝ))).congr_cofinite
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h] with i hi
  simp [toll,hi]

theorem band_zero (x y : C) (n : ℕ) :
    band x y 0 n = ∑ i ∈ Finset.range n, toll x y i := by
  simp [band, Nat.Ico_zero_eq_range]

theorem harm_bounded (x y : C) :
    harmonic.r x y ↔ ∃ r : ℝ, ∀ n, band x y 0 n ≤ r := by
  rw [harm_iff]
  simp only [band_zero]
  constructor
  · intro h
    exact ⟨_, fun n => h.sum_le_tsum _ (fun i _ => toll_nn x y i)⟩
  · rintro ⟨r,h⟩
    exact summable_of_sum_range_le (toll_nn x y) h

theorem band_split (x y : C) {a b : ℕ} (h : a ≤ b) :
    band x y 0 a + band x y a b = band x y 0 b := by
  rw [band_zero, band_zero]
  exact Finset.sum_range_add_sum_Ico _ h

theorem harm_tail {x y : C} (h : harmonic.r x y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ n, band x y m n ≤ ε := by
  have hs := (harm_iff x y).mp h
  have ht := hs.hasSum.tendsto_sum_nat
  filter_upwards [ht.eventually (lt_mem_nhds (sub_lt_self _ hε))] with m hm n
  rcases le_total m n with le | le
  · have hn := hs.sum_le_tsum (Finset.range n) (fun i _ => toll_nn x y i)
    unfold band
    rw [Finset.sum_Ico_eq_sub _ le]
    linarith
  · simp [band, Finset.Ico_eq_empty_of_le le, hε.le]

theorem enough {Z : Type} [TopologicalSpace Z] [BaireSpace Z]
    {V : Set Z} (ho : IsOpen V) (hne : V.Nonempty)
    {P : ℕ → Z → Prop} (hc : ∀ k, IsClosed {z | P k z}) (hall : ∀ z, ∃ k, P k z) :
    ∃ (k : ℕ) (U : Set Z), IsOpen U ∧ U.Nonempty ∧ U ⊆ V ∧ ∀ z ∈ U, P k z := by
  have u : ⋃ k, {z | P k z} = univ := Set.eq_univ_of_forall fun z => mem_iUnion.mpr (hall z)
  obtain ⟨z,hz,hh⟩ := (dense_iUnion_interior_of_closed hc u).inter_open_nonempty V ho hne
  obtain ⟨k,hk⟩ := mem_iUnion.mp hh
  exact ⟨k,_, ho.inter isOpen_interior, ⟨z,hz,hk⟩, inter_subset_left, fun _ h => interior_subset h.2⟩

theorem basic {x : C} {V : Set C} (h : V ∈ 𝓝 x) :
    ∃ n, PiNat.cylinder x n ⊆ V := by
  obtain ⟨U,sub,op,hx⟩ := mem_nhds_iff.mp h
  obtain ⟨_,⟨y,n,rfl⟩,hy,inc⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hx op
  exact ⟨n,(PiNat.mem_cylinder_iff_eq.mp hy).symm ▸ (inc.trans sub)⟩

theorem ends_reduce {m : ℕ → ℕ} (zero : m 0 = 0) (inc : StrictMono m)
    {x y u v : C} (h : ∀ k, |band u v (m k) (m (k+1)) - toll x y k| < err k) :
    harmonic.r x y ↔ harmonic.r u v := by
  have he : Summable err :=
    (summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have main (k : ℕ) :
      |band u v 0 (m k) - band x y 0 k| ≤ ∑' i, err i := by
    apply le_trans _ (he.sum_le_tsum (Finset.range k) fun i _ => (err_pos i).le)
    induction k with
    | zero => simp [zero,band]
    | succ k ih =>
      rw [← band_split u v (inc.monotone (Nat.le_succ k)), band_zero x y,
          Finset.sum_range_succ, Finset.sum_range_succ, ← band_zero]
      rw [add_sub_add_comm]
      exact (abs_add_le _ _).trans (add_le_add ih (h k).le)
  rw [harm_bounded, harm_bounded]
  constructor
  · rintro ⟨r,hr⟩
    refine ⟨r + ∑' i, err i, fun n => ?_⟩
    apply le_trans (band_mono u v le_rfl (inc.id_le n))
    linarith [(abs_le.mp (main n)).2, hr n]
  · rintro ⟨r,hr⟩
    exact ⟨r + ∑' i, err i, fun n => by linarith [(abs_le.mp (main n)).1, hr (m n)]⟩

end
end InvariantsUniversality.Chapter6.CM202

/-! ## Simultaneous stabilization of finitely many branches -/

open Set Filter Topology
open InvariantsUniversality.Chapter4.HighTargets

namespace InvariantsUniversality.Chapter6.CM202
noncomputable section

def key (k : ℕ) (x : C) : Fin k → Bool := fun i => x i.val
def fill (k : ℕ) (s : Fin k → Bool) : C := fun i => if h : i < k then s ⟨i,h⟩ else false

theorem fill_key (k : ℕ) (x : C) : Same k (fill k (key k x)) x :=
  fun i hi => by simp [fill, hi, key]

theorem finite_family {α : Type} {k : ℕ} {g : C → α}
    (dep : ∀ x y, Same k x y → g x = g y) : (range g).Finite := by
  refine (finite_range (fun s => g (fill k s))).subset ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨key k x, dep _ _ (fill_key k x)⟩

theorem stabilize {f : C → C} (cf : Continuous f)
    (hf : ∀ x y, harmonic.r x y → harmonic.r (f x) (f y))
    {k b : ℕ} {ψ : C → C ≃ₜ C}
    (dep : ∀ x y, Same k x y → ψ x = ψ y)
    (fix : ∀ x z i, b ≤ i → ψ x z i = z i)
    {W U : Set C} (wo : IsOpen W) (wn : W.Nonempty) (uo : IsOpen U)
    (ud : Dense (f ⁻¹' U)) (B : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∃ (M : ℕ) (V : Set C), B ≤ M ∧ IsOpen V ∧ V.Nonempty ∧ V ⊆ W ∧
      (∀ x, ∀ z ∈ V, ∀ w ∈ V, Same M (f (ψ x z)) (f (ψ x w))) ∧
      (∀ x y, ∀ z ∈ V, ∀ l, band (f (ψ x z)) (f (ψ y z)) M l ≤ ε) ∧
      ∀ x, ∀ z ∈ V, PiNat.cylinder (f (ψ x z)) M ⊆ U := by
  classical
  let I := ↥(range ψ)
  let _ : Fintype I := (finite_family dep).fintype
  let g (i : I) : C → C := f ∘ i.val
  have cg (i : I) : Continuous (g i) := cf.comp i.val.continuous
  have go (i : I) := uo.preimage (cg i)
  have gd (i : I) : Dense (g i ⁻¹' U) := by
    rw [dense_iff_inter_open]
    intro A oa na
    obtain ⟨_,⟨x,hx,rfl⟩,hy⟩ := ud.inter_open_nonempty _ (i.val.isOpenMap A oa) (na.image _)
    exact ⟨x,hx,hy⟩
  have ne := (dense_iInter_of_isOpen go gd).inter_open_nonempty _ wo wn
  let P (m : ℕ) (z : C) := ∀ i j : I, ∀ l, band (g i z) (g j z) m l ≤ ε
  have cl (m : ℕ) : IsClosed {z | P m z} := by
    simp only [P, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun l =>
      isClosed_le (band_continuous (cg i) (cg j) _ _) continuous_const
  have ex (z : C) : ∃ m, P m z := by
    suffices ∀ᶠ m in atTop, P m z from this.exists
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    apply harm_tail _ pos
    obtain ⟨i,⟨x,rfl⟩⟩ := i
    obtain ⟨j,⟨y,rfl⟩⟩ := j
    apply hf
    apply harm_eventual
    filter_upwards [eventually_ge_atTop b] with l hl
    exact (fix x z l hl).trans (fix y z l hl).symm
  obtain ⟨m,Y,yo,⟨z,hz⟩,ys,hy⟩ := enough (wo.inter (isOpen_iInter_of_finite go)) ne cl ex
  have ev : ∀ᶠ M in atTop, ∀ i : I, PiNat.cylinder (g i z) M ⊆ U := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨l,hl⟩ := basic (uo.mem_nhds (show g i z ∈ U from mem_iInter.mp (ys hz).2 i))
    filter_upwards [eventually_ge_atTop l] with M le
    exact (PiNat.cylinder_anti _ le).trans hl
  obtain ⟨M,⟨hB,hm⟩,hM⟩ := (((eventually_ge_atTop B).and (eventually_ge_atTop m)).and ev).exists
  let V := Y ∩ ⋂ i : I, g i ⁻¹' PiNat.cylinder (g i z) M
  have vo : IsOpen V := yo.inter (isOpen_iInter_of_finite fun i =>
    (PiNat.isOpen_cylinder (fun _ => Bool) _ _).preimage (cg i))
  let idx (x : C) : I := ⟨ψ x, mem_range_self x⟩
  have eq (x : C) (w : C) (hw : w ∈ V) : f (ψ x w) ∈ PiNat.cylinder (g (idx x) z) M :=
    mem_iInter.mp hw.2 (idx x)
  refine ⟨M,V,hB,vo,⟨z,hz,mem_iInter.mpr fun i => PiNat.self_mem_cylinder _ _⟩,
    fun _ h => (ys h.1).1,?_,?_,?_⟩
  · exact fun x v hv w hw i hi => (eq x v hv i hi).trans (eq x w hw i hi).symm
  · exact fun x y v hv l => (band_mono _ _ hm le_rfl).trans (hy v hv.1 (idx x) (idx y) l)
  · intro x v hv
    rw [PiNat.mem_cylinder_iff_eq.mp (eq x v hv)]
    exact hM (idx x)

end
end InvariantsUniversality.Chapter6.CM202

/-! ## Small image distances for late flips -/

open Set Filter Topology
open InvariantsUniversality.Chapter4.HighTargets

namespace InvariantsUniversality.Chapter6.CM202
noncomputable section

open MarkedFreeze Submeasure ClosedBankErgodicity IdealChoice

def turn (n : ℕ) (x : C) : C := fun i => if i = n then !x i else x i

/-- On a smaller open set, every sufficiently late single flip has small
total image distance. The Baire argument is on streams times the actual
Polish group of summable coordinate permutations. -/
theorem tiny {f : C → C} (cf : Continuous f)
    (hf : ∀ x y, harmonic.r x y → harmonic.r (f x) (f y))
    {V : Set C} (op : IsOpen V) (ne : V.Nonempty) {ε : ℝ} (pos : 0 < ε) :
    ∃ (z : C) (a : ℕ), PiNat.cylinder z a ⊆ V ∧
      ∀ n ≥ a, ∀ x ∈ PiNat.cylinder z a, ∀ m, band (f x) (f (turn n x)) 0 m ≤ ε := by
  obtain ⟨P,_,_,_,_,sm,_,rep⟩ := G12.harmonic_source
  let M := regularize P
  have : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Function.Injective Bool.toNat by decide)).polishSpace
  let act (p : C × TailGroup M) : C :=
    univTailHomeo (p.2 • univTailHomeo.symm p.1)
  have ca : Continuous act :=
    univTailHomeo.continuous.comp
      (continuous_snd.smul (univTailHomeo.symm.continuous.comp continuous_fst))
  have ha (p : C × TailGroup M) : harmonic.r p.1 (act p) := by
    rw [harmonic_iff_harmonicE2]
    have r := (rep (univTailHomeo.symm p.1) (p.2 • univTailHomeo.symm p.1)).mpr
      ((tailDiff_orbit M univ _ _).mpr ⟨p.2, rfl⟩)
    rwa [univTailHomeo.apply_symm_apply] at r
  let S (b : ℕ) (p : C × TailGroup M) :=
    ∀ m, band (f p.1) (f (act p)) b m ≤ ε/2
  have closed (b : ℕ) : IsClosed {p | S b p} := by
    simp only [S, ofPred_forall]
    exact isClosed_iInter fun m => isClosed_le
      (band_continuous (cf.comp continuous_fst) (cf.comp ca) b m) continuous_const
  obtain ⟨b,U,ou,⟨⟨z,g⟩,zg⟩,uv,hu⟩ :=
    enough (op.prod (isOpen_univ : IsOpen (univ : Set (TailGroup M))))
      (ne.prod univ_nonempty) closed (fun p =>
        (harm_tail (hf _ _ (ha p)) (half_pos pos)).exists)
  obtain ⟨W,hw,T,ht,sub⟩ := mem_nhds_prod_iff.mp (ou.mem_nhds zg)
  have lim : Tendsto (singletonFlip M) atTop (𝓝 1) := by
    rw [tendsto_iff_dist_tendsto_zero, Metric.tendsto_nhds]
    intro r hr
    have ev := (sm r hr).eventually_cofinite_notMem
    rw [Nat.cofinite_eq_atTop] at ev
    filter_upwards [ev] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, singletonFlip_dist_one]
    exact lt_of_not_ge fun h => hn ⟨mem_univ _, h⟩
  have gl : Tendsto (fun n => g * singletonFlip M n) atTop (𝓝 g) := by
    simpa only [mul_one] using (tendsto_const_nhds (x := g)).mul lim
  obtain ⟨l,hl⟩ := eventually_atTop.mp (gl.eventually ht)
  obtain ⟨d,hd⟩ := basic (inter_mem hw (cf.continuousAt.preimage_mem_nhds
    ((PiNat.isOpen_cylinder (fun _ => Bool) (f z) b).mem_nhds (PiNat.self_mem_cylinder _ _))))
  refine ⟨z,max d l,fun x hx =>
    (uv (sub (a := (x,g)) ⟨(hd (PiNat.cylinder_anti _ (le_max_left _ _) hx)).1,
      mem_of_mem_nhds ht⟩)).1, ?_⟩
  intro n hn x hx m
  have hx' := hd (PiNat.cylinder_anti _ (le_max_left _ _) hx)
  have hy' : turn n x ∈ PiNat.cylinder z d := by
    intro i hi
    have lt : i < n := lt_of_lt_of_le hi ((le_max_left _ _).trans hn)
    exact (ite_eq_right lt.ne).trans (hx i (hi.trans_le (le_max_left _ _)))
  have hy := hd hy'
  have eq : act (x,g * singletonFlip M n) = act (turn n x,g) := by
    have hs : singletonFlip M n • univTailHomeo.symm x = univTailHomeo.symm (turn n x) := by
      funext i
      rw [singletonFlip_apply]
      rfl
    change univTailHomeo ((g * singletonFlip M n) • _) = _
    rw [mul_smul, hs]
  have h₁ := hu (x,g * singletonFlip M n) (sub ⟨hx'.1, hl n ((le_max_right _ _).trans hn)⟩) m
  have h₂ := hu (turn n x,g) (sub ⟨hy.1, mem_of_mem_nhds ht⟩) m
  rw [eq] at h₁
  have zz : band (f x) (f (turn n x)) 0 b = 0 := by
    rw [band_same (u := f z) (v := f z) hx'.2 hy.2]
    simp [band,toll]
  rcases le_total b m with le | le
  · rw [← band_split _ _ le, zz, zero_add]
    refine (band_triangle _ (f (act (turn n x,g))) _ _ _).trans ?_
    rw [band_comm (f (act _)) (f (turn n x))]
    exact (add_le_add h₁ h₂).trans (by simp)
  · exact (band_mono _ _ le_rfl le).trans (zz.le.trans pos.le)

end
end InvariantsUniversality.Chapter6.CM202

/-! ## First crossing by a consecutive input band -/

open Set Filter Topology
open InvariantsUniversality.Chapter4.HighTargets

namespace InvariantsUniversality.Chapter6.CM202
noncomputable section

def turnBand (a b : ℕ) (x : C) : C :=
  fun i => if a ≤ i ∧ i < b then !x i else x i

theorem turnBand_cont (a b : ℕ) : Continuous (turnBand a b) := by
  apply continuous_pi
  intro i
  by_cases h : a ≤ i ∧ i < b
  · simp only [turnBand, ite_eq_left h]
    exact (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply i)
  · simp only [turnBand, ite_eq_right h]
    exact continuous_apply i

def swapBand (a b : ℕ) : C ≃ₜ C where
  toFun := turnBand a b
  invFun := turnBand a b
  left_inv := fun x => funext fun i => by unfold turnBand; split <;> simp
  right_inv := fun x => funext fun i => by unfold turnBand; split <;> simp
  continuous_toFun := turnBand_cont _ _
  continuous_invFun := turnBand_cont _ _

theorem fixes {a b i : ℕ} (x : C) (h : i < a ∨ b ≤ i) :
    swapBand a b x i = x i := by
  change (if a ≤ i ∧ i < b then _ else _) = _
  rw [ite_eq_right (by omega)]

theorem not_harm_above (a : ℕ) (x : C) :
    ¬ harmonic.r x (fun i => if a ≤ i then !x i else x i) := by
  intro h
  have hw : Summable wt := by
    apply ((harm_iff _ _).mp h).congr_cofinite
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop a] with i hi
    simp only [toll, ite_eq_left hi]
    cases x i <;> simp
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => (wt_pos i).le)).mpr
    Real.tendsto_sum_range_one_div_nat_succ_atTop hw

theorem cross {u v : C} (h : ¬ harmonic.r u v) (m : ℕ) {t : ℝ} (pt : 0 < t) :
    ∃ L, t < band u v m L := by
  by_contra! hc
  apply h
  apply (harm_bounded _ _).mpr
  refine ⟨band u v 0 m + t, fun n => ?_⟩
  rcases le_total m n with le | le
  · rw [← band_split u v le]
    exact add_le_add le_rfl (hc n)
  · exact (band_mono _ _ le_rfl le).trans (le_add_of_nonneg_right pt.le)

theorem first_cross {f : C → C} (cf : Continuous f)
    (hf : ∀ x y, harmonic.r x y ↔ harmonic.r (f x) (f y))
    {V : Set C} (op : IsOpen V) (ne : V.Nonempty) (m floor : ℕ)
    {t δ : ℝ} (pt : 0 < t) (pd : 0 < δ) :
    ∃ (a b L : ℕ) (W : Set C), floor ≤ a ∧ a < b ∧ IsOpen W ∧ W.Nonempty ∧
      W ⊆ V ∧ MapsTo (swapBand a b) W V ∧
      (∀ x ∈ W, t < band (f x) (f (swapBand a b x)) m L) ∧
      ∀ x ∈ W, ∀ l, band (f x) (f (swapBand a b x)) m l ≤ t + δ := by
  classical
  obtain ⟨z,d,sub,small⟩ := tiny cf (fun x y => (hf x y).mp) op ne pd
  let a := max floor d
  have da : d ≤ a := le_max_right _ _
  let y : C := fun i => if a ≤ i then !z i else z i
  have bad : ¬harmonic.r (f z) (f y) := mt (hf z y).mpr (not_harm_above a z)
  obtain ⟨l,hl⟩ := cross bad m pt
  let S := PiNat.cylinder z d
  have fix (b : ℕ) (x : C) (hx : x ∈ S) : swapBand a b x ∈ S :=
    fun i hi => (fixes x (.inl (hi.trans_le da))).trans (hx i hi)
  let Q (b : ℕ) := ∃ x ∈ S, ∃ L, t < band (f x) (f (swapBand a b x)) m L
  have hex : ∃ b, Q b := by
    obtain ⟨b,hb⟩ := basic (cf.continuousAt.preimage_mem_nhds
      ((PiNat.isOpen_cylinder (fun _ => Bool) (f y) l).mem_nhds (PiNat.self_mem_cylinder _ _)))
    have h : swapBand a b z ∈ PiNat.cylinder y b := by
      intro i hi
      change turnBand a b z i = y i
      simp [turnBand, y, hi]
    exact ⟨b,z,PiNat.self_mem_cylinder _ _,l, by
      rw [band_same (u := f z) (v := f y) (fun _ _ => rfl) (hb h)]
      exact hl⟩
  let b := Nat.find hex
  obtain ⟨u,hu,L,hL⟩ := Nat.find_spec hex
  have ab : a < b := by
    by_contra! ba
    have eq : swapBand a b u = u :=
      funext fun i => fixes u (by omega)
    change t < band (f u) (f (swapBand a b u)) m L at hL
    rw [eq] at hL
    simp only [band,toll,ne_eq,not_true_eq_false,ite_false,Finset.sum_const_zero] at hL
    exact (not_lt.mpr pt.le) hL
  let W := S ∩ {x | t < band (f x) (f (swapBand a b x)) m L}
  have wo : IsOpen W := (PiNat.isOpen_cylinder (fun _ => Bool) z d).inter
    (isOpen_lt continuous_const (band_continuous cf (cf.comp (swapBand a b).continuous) m L))
  refine ⟨a,b,L,W, le_max_left _ _,ab,wo,⟨u,hu,hL⟩,fun _ hx => sub hx.1,
    fun x hx => sub (fix b x hx.1),fun _ hx => hx.2,?_⟩
  intro x hx r
  let v := swapBand a (b-1) x
  have prev : band (f x) (f v) m r ≤ t := by
    apply le_of_not_gt
    intro h
    exact Nat.find_min hex (show b-1 < b by omega) ⟨x,hx.1,r,h⟩
  have eq : swapBand a b x = turn (b-1) v := by
    funext i
    change turnBand a b x i = turn (b-1) (turnBand a (b-1) x) i
    unfold turn turnBand
    split_ifs <;> first | rfl | omega
  rw [eq]
  apply (band_triangle _ (f v) _ _ _).trans
  exact add_le_add prev ((band_mono _ _ (Nat.zero_le m) le_rfl).trans
    (small _ (by omega) v (fix _ x hx.1) r))

end
end InvariantsUniversality.Chapter6.CM202

/-! ## One step of the prefix construction -/

open Set Filter Topology
open InvariantsUniversality.Chapter4.HighTargets

namespace InvariantsUniversality.Chapter6.CM202
noncomputable section

structure Stage (f : C → C) (n : ℕ) where
  m : ℕ
  φ : C → C ≃ₜ C
  dep : ∀ x y, Same n x y → φ x = φ y
  fix : ∀ x z i, m ≤ i → φ x z i = z i
  V : Set C
  op : IsOpen V
  ne : V.Nonempty
  stable : ∀ x, ∀ z ∈ V, ∀ w ∈ V, Same m (f (φ x z)) (f (φ x w))
  close : ∀ x y, ∀ z ∈ V, ∀ l, band (f (φ x z)) (f (φ y z)) m l ≤ err n / 8

def start (f : C → C) : Stage f 0 where
  m := 0
  φ := fun _ => Homeomorph.refl C
  dep := fun _ _ _ => rfl
  fix := fun _ _ _ _ => rfl
  V := univ
  op := isOpen_univ
  ne := univ_nonempty
  stable := fun _ _ _ _ _ _ hi => False.elim (Nat.not_lt_zero _ hi)
  close := by
    intros
    simp only [band,toll,ne_eq,not_true_eq_false,ite_false,Finset.sum_const_zero]
    exact div_nonneg (err_pos _).le (by norm_num)

variable {f : C → C} {n : ℕ}

def Stage.val (s : Stage f n) (x : C) : C := f (s.φ x s.ne.choose)

def Marker (m M n : ℕ) (g : C → C) : Prop :=
  ∃ a b, m ≤ a ∧ a < b ∧ b ≤ M ∧ ∀ x y i, m ≤ i → i < M →
    (g x i ≠ g y i ↔ x n ≠ y n ∧ a ≤ i ∧ i < b)

def Next (s : Stage f n) (r : Stage f (n+1)) (U : Set C) : Prop :=
  s.m < r.m ∧ (∀ x, Same s.m (r.val x) (s.val x)) ∧
  (∀ x y, |band (r.val x) (r.val y) s.m r.m - toll x y n| < err n / 2) ∧
  (∀ x, PiNat.cylinder (r.val x) r.m ⊆ U) ∧
  (f = id → Marker s.m r.m n r.val)

def pick (a b : ℕ) (c : Bool) : C ≃ₜ C :=
  if c then swapBand a b else Homeomorph.refl C

theorem pick_diff (a b i : ℕ) (z : C) (c d : Bool) :
    pick a b c z i ≠ pick a b d z i ↔ c ≠ d ∧ a ≤ i ∧ i < b := by
  have h (v : Bool) : pick a b v z i = (if v then turnBand a b z i else z i) := by
    cases v <;> rfl
  rw [h,h]
  by_cases e : a ≤ i ∧ i < b <;> cases c <;> cases d <;> simp [turnBand,e]

theorem estimate {m M : ℕ} {A : Bool → C} {u v x y : C}
    (left : band u (A (x n)) m M ≤ err n / 8)
    (right : band (A (y n)) v m M ≤ err n / 8)
    (lo : wt n < band (A false) (A true) m M)
    (hi : band (A false) (A true) m M ≤ wt n + err n / 8) :
    |band u v m M - toll x y n| < err n / 2 := by
  have main : |band (A (x n)) (A (y n)) m M - toll x y n| ≤ err n / 8 := by
    have d : |band (A false) (A true) m M - wt n| ≤ err n / 8 :=
      abs_le.mpr ⟨by linarith [err_pos n], by linarith⟩
    by_cases eq : x n = y n
    · simp only [toll,eq,band,ne_eq,not_true_eq_false,ite_false,Finset.sum_const_zero,
        sub_zero,abs_zero]
      exact div_nonneg (err_pos _).le (by norm_num)
    · rw [toll, ite_eq_left eq]
      cases hx : x n <;> cases hy : y n
      · exact False.elim (eq (hx.trans hy.symm))
      · exact d
      · rwa [band_comm]
      · exact False.elim (eq (hx.trans hy.symm))
  have a := band_triangle u (A (x n)) v m M
  have b := band_triangle (A (x n)) (A (y n)) v m M
  have c := band_triangle (A (x n)) u (A (y n)) m M
  have d := band_triangle u v (A (y n)) m M
  rw [band_comm (A (x n)) u] at c
  rw [band_comm v (A (y n))] at d
  rw [abs_le] at main
  rw [abs_lt]
  constructor <;> linarith [err_pos n]

theorem step (cf : Continuous f)
    (hf : ∀ x y, harmonic.r x y ↔ harmonic.r (f x) (f y))
    (s : Stage f n) {U : Set C} (uo : IsOpen U) (ud : Dense (f ⁻¹' U)) :
    ∃ r, Next s r U := by
  let o : C := fun _ => false
  let q := s.φ o
  have eq (x : C) : harmonic.r x (q x) := by
    apply harm_eventual
    filter_upwards [eventually_ge_atTop s.m] with i hi
    exact (s.fix _ _ _ hi).symm
  have red (x y : C) : harmonic.r x y ↔ harmonic.r ((f ∘ q) x) ((f ∘ q) y) := by
    rw [Function.comp_apply,Function.comp_apply,← hf]
    exact ⟨fun h => harmonic.trans (harmonic.symm (eq x)) (harmonic.trans h (eq y)),
      fun h => harmonic.trans (eq x) (harmonic.trans h (harmonic.symm (eq y)))⟩
  obtain ⟨a,b,L,W,ma,ab,wo,wn,sub,sw,low,high⟩ :=
    first_cross (cf.comp q.continuous) red s.op s.ne s.m s.m (wt_pos n)
      (show 0 < err n / 8 by exact div_pos (err_pos _) (by norm_num))
  let ψ (x : C) := (pick a b (x n)).trans (s.φ x)
  have dep (x y : C) (h : Same (n+1) x y) : ψ x = ψ y := by
    unfold ψ
    rw [h n (Nat.lt_succ_self n),s.dep x y (fun i hi => h i (Nat.lt_succ_of_lt hi))]
  have point (x z : C) (i : ℕ) (hi : s.m ≤ i) : ψ x z i = pick a b (x n) z i :=
    s.fix x _ _ hi
  have fix (x z : C) (i : ℕ) (hi : b ≤ i) : ψ x z i = z i := by
    rw [point _ _ _ (by omega)]
    cases x n
    · rfl
    · exact fixes z (.inr hi)
  have inside (c : Bool) {z : C} (hz : z ∈ W) : pick a b c z ∈ s.V := by
    cases c
    · exact sub hz
    · exact sw hz
  obtain ⟨M,V,ge,op,ne,vs,st,cl,cover⟩ :=
    stabilize cf (fun x y => (hf x y).mp) dep fix wo wn uo ud (max b L)
      (show 0 < err (n+1) / 8 from div_pos (err_pos _) (by norm_num))
  have bM : b ≤ M := (le_max_left _ _).trans ge
  have lM : L ≤ M := (le_max_right _ _).trans ge
  have mM : s.m < M := by omega
  let r : Stage f (n+1) := ⟨M,ψ,dep,fun x z i h => fix x z i (bM.trans h),V,op,ne,st,cl⟩
  let z := ne.choose
  have hz : z ∈ W := vs ne.choose_spec
  refine ⟨r,mM,fun x => s.stable x _ (inside (x n) hz) _ s.ne.choose_spec,?_,
    fun x => cover x z ne.choose_spec,?_⟩
  · intro x y
    let A (c : Bool) := f (q (pick a b c z))
    exact estimate (A := A) (x := x) (y := y)
      (s.close x o _ (inside (x n) hz) M) (s.close o y _ (inside (y n) hz) M)
      ((low z hz).trans_le (band_mono _ _ le_rfl lM)) (high z hz M)
  · intro hi
    refine ⟨a,b,ma,ab,bM,?_⟩
    intro x y i mi _
    change (f (ψ x z) i ≠ f (ψ y z) i ↔ _)
    rw [hi,id_eq,id_eq,point x _ i mi,point y _ i mi]
    exact pick_diff a b i z _ _

end
end InvariantsUniversality.Chapter6.CM202

/-! ## The limiting tree and its continuous embedding -/

open Set Filter Topology
open InvariantsUniversality.Chapter4.HighTargets

namespace InvariantsUniversality.Chapter6.CM202
noncomputable section

structure Blocks (m : ℕ → ℕ) (g : C → C) : Prop where
  zero : m 0 = 0
  inc : StrictMono m
  dep : ∀ n x y, Same n x y → Same (m n) (g x) (g y)
  dist : ∀ n x y, |band (g x) (g y) (m n) (m (n+1)) - toll x y n| < err n / 2

variable {m : ℕ → ℕ} {g : C → C}

theorem Blocks.cont (h : Blocks m g) : Continuous g := by
  apply continuous_pi
  intro i
  rw [continuous_iff_continuousAt]
  intro x
  apply (tendsto_const_nhds (x := g x i)).congr'
  filter_upwards [(PiNat.isOpen_cylinder (fun _ => Bool) x (i+1)).mem_nhds
    (PiNat.self_mem_cylinder _ _)] with y hy
  exact (h.dep _ y x hy i (Nat.lt_succ_self i |>.trans_le (h.inc.id_le _))).symm

theorem Blocks.red (h : Blocks m g) (x y : C) :
    harmonic.r x y ↔ harmonic.r (g x) (g y) :=
  ends_reduce h.zero h.inc fun k => (h.dist k x y).trans (half_lt_self (err_pos k))

theorem err_lt (i : ℕ) : err i < wt i := by
  induction i with
  | zero => norm_num [err,wt]
  | succ n ih =>
    have e : err (n+1) = err n / 2 := by unfold err; rw [pow_succ]; ring
    rw [e]
    apply lt_of_lt_of_le (div_lt_div_of_pos_right ih (by norm_num : (0:ℝ) < 2))
    unfold wt
    push_cast
    field_simp
    linarith

theorem Blocks.inj (h : Blocks m g) : Function.Injective g := by
  intro x y he
  funext n
  by_contra ne
  have d := h.dist n x y
  rw [toll,ite_eq_left ne,he] at d
  simp only [band,toll,ne_eq,not_true_eq_false,ite_false,Finset.sum_const_zero,
    zero_sub,abs_neg,abs_of_pos (wt_pos n)] at d
  exact (not_lt.mpr (err_lt n).le) (d.trans (half_lt_self (err_pos n)))

def wordTree (m : ℕ → ℕ) (g : C → C) (n : ℕ) (s : Fin n → Bool) : Fin (m n) → Bool :=
  key (m n) (g (fill n s))

theorem Blocks.tree (h : Blocks m g) (n : ℕ) (x : C) :
    wordTree m g n (key n x) = key (m n) (g x) :=
  funext fun i => h.dep n _ _ (fill_key n x) i i.isLt

variable {f : C → C}

theorem fuse {U : ℕ → Set C} (cf : Continuous f)
    (s : ∀ n, Stage f n) (zero : (s 0).m = 0)
    (succ : ∀ n, Next (s n) (s (n+1)) (U n)) :
    ∃ (m : ℕ → ℕ) (g : C → C), Blocks m g ∧ range g ⊆ range f ∧
      range g ⊆ ⋂ n, U n ∧ (f = id → ∀ n, Marker (m n) (m (n+1)) n g) := by
  let m (n : ℕ) := (s n).m
  let v (n : ℕ) := (s n).val
  let g (x : C) : C := fun i => v (i+1) x i
  have inc : StrictMono m := strictMono_nat_of_lt_succ fun n => (succ n).1
  have st (x : C) (n j : ℕ) (le : n ≤ j) : Same (m n) (v j x) (v n x) := by
    induction j, le using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ j le ih =>
      exact fun i hi => ((succ j).2.1 x i (hi.trans_le (inc.monotone le))).trans (ih i hi)
  have lim (n : ℕ) (x : C) : Same (m n) (g x) (v n x) := by
    intro i hi
    have il := (Nat.lt_succ_self i).trans_le (inc.id_le (i+1))
    exact (st x (i+1) (max n (i+1)) (le_max_right _ _) i il).symm.trans
      (st x n (max n (i+1)) (le_max_left _ _) i hi)
  refine ⟨m,g,⟨zero,inc,?_,?_⟩,?_,?_,?_⟩
  · intro n x y eq i hi
    rw [lim n x i hi, lim n y i hi]
    unfold v Stage.val
    rw [(s n).dep _ _ eq]
  · intro n x y
    rw [band_same (lim (n+1) x) (lim (n+1) y)]
    exact (succ n).2.2.1 x y
  · rintro _ ⟨x,rfl⟩
    have t : Tendsto (fun n => v n x) atTop (𝓝 (g x)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply (tendsto_const_nhds (x := g x i)).congr'
      filter_upwards [eventually_gt_atTop i] with n hn
      exact lim n x i (hn.trans_le (inc.id_le n))
    exact (isCompact_range cf).isClosed.mem_of_tendsto t
      (Eventually.of_forall fun n => ⟨(s n).φ x (s n).ne.choose,rfl⟩)
  · rintro _ ⟨x,rfl⟩
    exact mem_iInter.mpr fun n => (succ n).2.2.2.1 x (lim (n+1) x)
  · intro hi n
    obtain ⟨a,b,ma,ab,bM,h⟩ := (succ n).2.2.2.2 hi
    refine ⟨a,b,ma,ab,bM,?_⟩
    intro x y i il ir
    rw [lim _ x i ir,lim _ y i ir]
    exact h x y i il ir

theorem fusion (cf : Continuous f)
    (hf : ∀ x y, harmonic.r x y ↔ harmonic.r (f x) (f y))
    (U : ℕ → Set C) (uo : ∀ n, IsOpen (U n)) (ud : ∀ n, Dense (f ⁻¹' U n)) :
    ∃ (m : ℕ → ℕ) (g : C → C), Blocks m g ∧ range g ⊆ range f ∧
      range g ⊆ ⋂ n, U n ∧ (f = id → ∀ n, Marker (m n) (m (n+1)) n g) := by
  let s : ∀ n, Stage f n := Nat.rec (motive := Stage f) (start f)
    (fun n r => (step cf hf r (uo n) (ud n)).choose)
  exact fuse cf s rfl fun n => (step cf hf (s n) (uo n) (ud n)).choose_spec

end
end InvariantsUniversality.Chapter6.CM202

/-! ## Marker copies and compression within a fixed compact range -/

open Set Filter Topology
open InvariantsUniversality.Chapter4.HighTargets

namespace InvariantsUniversality.Chapter6.CM202
noncomputable section

abbrev X₂ := Quotient harmonic

def cls (x : C) : X₂ := Quotient.mk harmonic x

theorem cls_eq (x y : C) : cls x = cls y ↔ harmonic.r x y :=
  ⟨Quotient.exact, Quotient.sound⟩

theorem marker_copy {D : Set C} (hd : D ∈ residual C) :
    ∃ m g, Blocks m g ∧ range g ⊆ D ∧ (∀ n, Marker (m n) (m (n+1)) n g) ∧
      Continuous g ∧ Function.Injective g ∧ IsCompact (range g) ∧
      ∀ x y, harmonic.r x y ↔ harmonic.r (g x) (g y) := by
  obtain ⟨S,sub,gd,d⟩ := mem_residual.mp hd
  obtain ⟨U,uo,eq⟩ := gd.eq_iInter_nat
  have ud (n : ℕ) : Dense (id ⁻¹' U n) :=
    d.mono (eq.subset.trans (iInter_subset U n))
  obtain ⟨m,g,h,_,hs,mark⟩ := fusion continuous_id (fun x y => Iff.rfl) U uo ud
  exact ⟨m,g,h,hs.trans (eq.symm.subset.trans sub),mark rfl,h.cont,h.inj,
    isCompact_range h.cont,h.red⟩

theorem block_copy {K : Set C} {f : C → C} (cf : Continuous f) (sub : range f ⊆ K)
    (hf : ∀ x y, harmonic.r x y ↔ harmonic.r (f x) (f y)) :
    ∃ m g, Blocks m g ∧ range g ⊆ range f ∧ range g ⊆ K ∧
      Continuous g ∧ Function.Injective g ∧
      (∀ x y, harmonic.r x y ↔ harmonic.r (g x) (g y)) ∧
      (∀ n x, wordTree m g n (key n x) = key (m n) (g x)) ∧
      ∀ n x y,
        (x n = y n → band (g x) (g y) (m n) (m (n+1)) < (1/2 : ℝ)^(n+2)) ∧
        (x n ≠ y n → |band (g x) (g y) (m n) (m (n+1)) - 1/((n:ℝ)+1)| <
          (1/2 : ℝ)^(n+2)) := by
  obtain ⟨m,g,h,s,_,_⟩ := fusion cf hf (fun _ => univ) (fun _ => isOpen_univ)
    (fun _ => dense_univ)
  refine ⟨m,g,h,s,s.trans sub,h.cont,h.inj,h.red,h.tree,?_⟩
  intro n x y
  have e := (h.dist n x y).trans (half_lt_self (err_pos n))
  constructor
  · intro he
    rw [toll,ite_eq_right (not_not.mpr he),sub_zero,abs_of_nonneg (band_nn _ _ _ _)] at e
    exact e
  · intro he
    rw [toll,ite_eq_left he] at e
    exact e

/-- A lift on a residual domain supplies a single compact representative set.
Both the marker map and the compression into that very set are retained. -/
theorem lifted_compact {A : Set X₂} (i : X₂ ↪ A) {D : Set C} (hd : D ∈ residual C)
    {u : C → C} (cu : ContinuousOn u D) (lift : ∀ x ∈ D, cls (u x) = (i (cls x)).val) :
    ∃ a p m g, Blocks a p ∧ range p ⊆ D ∧ (∀ n, Marker (a n) (a (n+1)) n p) ∧
      Continuous (u ∘ p) ∧ (∀ x y, harmonic.r x y ↔ harmonic.r (u (p x)) (u (p y))) ∧
      IsCompact (range (u ∘ p)) ∧ range (u ∘ p) ⊆ cls ⁻¹' A ∧
      Blocks m g ∧ range g ⊆ range (u ∘ p) ∧ (∀ x, cls (g x) ∈ A) ∧
      ∀ x y, harmonic.r x y ↔ harmonic.r (g x) (g y) := by
  obtain ⟨a,p,hp,s,mark,cp,_,_,red⟩ := marker_copy hd
  have mem (x : C) : p x ∈ D := s (mem_range_self _)
  have cf : Continuous (u ∘ p) := cu.comp_continuous cp mem
  have hf (x y : C) : harmonic.r x y ↔ harmonic.r ((u ∘ p) x) ((u ∘ p) y) := by
    rw [red x y, ← cls_eq, ← cls_eq,Function.comp_apply,Function.comp_apply,
      lift _ (mem x),lift _ (mem y),Subtype.val_inj,i.injective.eq_iff]
  have sub : range (u ∘ p) ⊆ cls ⁻¹' A := by
    rintro _ ⟨x,rfl⟩
    change cls (u (p x)) ∈ A
    rw [lift _ (mem x)]
    exact (i (cls (p x))).property
  obtain ⟨m,g,h,s',target,_,_,rg,_,_⟩ := block_copy cf sub hf
  exact ⟨a,p,m,g,hp,s,mark,cf,hf,isCompact_range cf,sub,h,s',
    fun x => target (mem_range_self x),rg⟩

end
end InvariantsUniversality.Chapter6.CM202

/-! ## Countable moves and locally constant plays -/

open Set Filter Topology
open InvariantsUniversality.Chapter4.HighTargets

namespace InvariantsUniversality.Chapter6.CM202
noncomputable section

namespace LiftGame

abbrev Word := Σ n : ℕ, Fin n → Bool
def emptyWord : Word := ⟨0, fun _ => false⟩
def cyl (s : Word) := PiNat.cylinder (fill s.1 s.2) s.1
def initial (n : ℕ) (x : C) : Word := ⟨n,key n x⟩

theorem cyl_initial (n : ℕ) (x : C) : cyl (initial n x) = PiNat.cylinder x n :=
  PiNat.mem_cylinder_iff_eq.mp (fill_key n x)

theorem cyl_open (s : Word) : IsOpen (cyl s) :=
  PiNat.isOpen_cylinder (fun _ => Bool) _ _

theorem cyl_mem (s : Word) : (cyl s).Nonempty := ⟨_,PiNat.self_mem_cylinder _ _⟩

theorem cyl_local (s : Word) (x : C) : ∀ᶠ y in 𝓝 x, y ∈ cyl s ↔ x ∈ cyl s := by
  filter_upwards [(PiNat.isOpen_cylinder (fun _ => Bool) x s.1).mem_nhds
    (PiNat.self_mem_cylinder _ _)] with y hy
  exact ⟨fun h i hi => (hy i hi).symm.trans (h i hi),fun h i hi => (hy i hi).trans (h i hi)⟩

def Pad (s t : Word) : Prop := s.1 < t.1 ∧ cyl t ⊆ cyl s

open scoped Classical in
def move (s t : Word) : Word :=
  if Pad s t then t else initial (s.1+1) (fill s.1 s.2)

theorem move_pad (s t : Word) : Pad s (move s t) := by
  unfold move
  split
  · assumption
  · refine ⟨Nat.lt_succ_self _,?_⟩
    rw [cyl_initial]
    exact PiNat.cylinder_anti _ (Nat.le_succ _)

theorem hit_dense {s : Word} {F : ℕ → Word}
    (ex : ∀ t, Pad s t → ∃ n, cyl (F n) ⊆ cyl t) :
    IsOpen ((cyl s)ᶜ ∪ ⋃ n, cyl (F n)) ∧ Dense ((cyl s)ᶜ ∪ ⋃ n, cyl (F n)) := by
  have op : IsOpen (cyl s)ᶜ := isOpen_iff_mem_nhds.mpr fun x hx =>
    (cyl_local s x).mono fun _ hy h => hx (hy.mp h)
  refine ⟨op.union (isOpen_iUnion fun n => cyl_open _),dense_iff_inter_open.mpr ?_⟩
  rintro V vo ⟨x,hx⟩
  by_cases h : x ∈ cyl s
  · obtain ⟨m,hm⟩ := basic ((vo.inter (cyl_open s)).mem_nhds ⟨hx,h⟩)
    let t := initial (m+s.1+1) x
    have sub : cyl t ⊆ V ∩ cyl s := by
      unfold t
      rw [cyl_initial]
      exact (PiNat.cylinder_anti _ (by omega : m ≤ m+s.1+1)).trans hm
    obtain ⟨n,hn⟩ := ex t ⟨show s.1 < m+s.1+1 by omega,sub.trans inter_subset_right⟩
    obtain ⟨y,hy⟩ := cyl_mem (F n)
    exact ⟨y,(sub (hn hy)).1,Or.inr (mem_iUnion.mpr ⟨n,hy⟩)⟩
  · exact ⟨x,hx,Or.inl h⟩

open scoped Classical in
def least (F : ℕ → Word) (x : C) : ℕ :=
  if h : ∃ n, x ∈ cyl (F n) then Nat.find h else 0

theorem least_spec (F : ℕ → Word) {x : C} (h : ∃ n, x ∈ cyl (F n)) :
    x ∈ cyl (F (least F x)) ∧ ∀ᶠ y in 𝓝 x, least F y = least F x := by
  classical
  have aux (z : C) (hz : ∃ n, z ∈ cyl (F n)) :
      z ∈ cyl (F (least F z)) ∧ ∀ i < least F z, z ∉ cyl (F i) := by
    unfold least
    rw [dite_eq_left hz]
    exact ⟨Nat.find_spec hz,fun _ hi => Nat.find_min hz hi⟩
  have a := aux x h
  refine ⟨a.1,?_⟩
  have ev : ∀ᶠ y in 𝓝 x, ∀ i ∈ Iic (least F x), y ∈ cyl (F i) ↔ x ∈ cyl (F i) :=
    (eventually_all_finite (finite_Iic _)).mpr fun i _ => cyl_local _ _
  filter_upwards [ev] with y hy
  have hit := (hy _ (mem_Iic.mpr le_rfl)).mpr a.1
  have b := aux y ⟨_,hit⟩
  exact le_antisymm (le_of_not_gt fun l => b.2 _ l hit)
    (le_of_not_gt fun l => a.2 _ l ((hy _ (mem_Iic.mpr l.le)).mp b.1))

variable {S : Type} [Countable S]

theorem plays (pos : S → Word) (next : S → Bool → ℕ → S)
    (ex : ∀ s b t, Pad (pos s) t → ∃ n, cyl (pos (next s b n)) ⊆ cyl t) :
    ∃ D : Set C, IsGδ D ∧ Dense D ∧ ∀ (s₀ : S) (bits : C),
      ∃ h : C → ℕ → S, (∀ x, h x 0 = s₀) ∧ ∀ x ∈ D, x ∈ cyl (pos s₀) →
      ∀ j, x ∈ cyl (pos (h x j)) ∧ (∃ n, h x (j+1) = next (h x j) (bits j) n) ∧
      ∀ᶠ y in 𝓝 x, h y j = h x j := by
  let F (s : S) (b : Bool) (n : ℕ) := pos (next s b n)
  let U (p : S × Bool) := (cyl (pos p.1))ᶜ ∪ ⋃ n, cyl (F p.1 p.2 n)
  have ho (p : S × Bool) : IsOpen (U p) := (hit_dense (ex p.1 p.2)).1
  have hd (p : S × Bool) : Dense (U p) := (hit_dense (ex p.1 p.2)).2
  refine ⟨⋂ p, U p, IsGδ.iInter_of_isOpen ho, dense_iInter_of_isOpen ho hd,?_⟩
  intro s₀ bits
  let h (x : C) : ℕ → S := Nat.rec s₀ fun j s => next s (bits j) (least (F s (bits j)) x)
  refine ⟨h,fun _ => rfl,?_⟩
  intro x hx h₀ j
  have aux (k : ℕ) : x ∈ cyl (pos (h x k)) ∧ ∀ᶠ y in 𝓝 x, h y k = h x k := by
    induction k with
    | zero => exact ⟨h₀,Eventually.of_forall fun _ => rfl⟩
    | succ k ih =>
      have hU := mem_iInter.mp hx (h x k,bits k)
      have a := least_spec (F (h x k) (bits k)) (mem_iUnion.mp (hU.resolve_left (not_not.mpr ih.1)))
      refine ⟨a.1,?_⟩
      filter_upwards [ih.2,a.2] with y hy he
      change next (h y k) (bits k) (least (F (h y k) (bits k)) y) =
        next (h x k) (bits k) (least (F (h x k) (bits k)) x)
      rw [hy,he]
  exact ⟨(aux j).1,⟨_,rfl⟩,(aux j).2⟩

end LiftGame

end
end InvariantsUniversality.Chapter6.CM202

/-! ## The uniformization game for a specified injection -/

open Set Filter Topology
open InvariantsUniversality.Chapter4.HighTargets

namespace InvariantsUniversality.Chapter6.CM202
noncomputable section

namespace LiftGame

/- Each player enlarges the current finite word. A move naming a non-extension
   pads by one bit. II also emits one bit. Histories list the opponent's moves
   newest first. No real parameter or strategy is chosen for each input. -/
abbrev First := List (ℕ × Bool) → ℕ
abbrev Second := List ℕ → ℕ × Bool

variable (w : ℕ → Word)

def afterI (σ : First) : List (ℕ × Bool) → Word
  | [] => move emptyWord (w (σ []))
  | (n,b)::h => move (move (afterI σ h) (w n)) (w (σ ((n,b)::h)))

def afterII (τ : Second) : List ℕ → Word
  | [] => emptyWord
  | n::h => move (move (afterII τ h) (w n)) (w (τ (n::h)).1)

def winsI (R : C → C → Prop) (σ : First) : Prop :=
  ∀ (h : ℕ → List (ℕ × Bool)) (x y : C), h 0 = [] →
    (∀ j, ∃ n, h (j+1) = (n,y j)::h j) →
    (∀ j, x ∈ cyl (afterI w σ (h j))) → ¬R x y

def winsII (R : C → C → Prop) (τ : Second) : Prop :=
  ∀ (h : ℕ → List ℕ) (x : C), h 0 = [] →
    (∀ j, ∃ n, h (j+1) = n::h j) →
    (∀ j, x ∈ cyl (afterII w τ (h j))) →
    R x (fun j => (τ (h (j+1))).2)

def Determined (R : C → C → Prop) : Prop :=
  (∃ σ, winsI w R σ) ∨ ∃ τ, winsII w R τ

variable {w} {R : C → C → Prop}

theorem first_loses (hw : Function.Surjective w) (total : ∀ x, ∃ y, R x y) (σ : First) :
    ¬ winsI w R σ := by
  let pos := afterI w σ
  let next (h : List (ℕ × Bool)) (b : Bool) (n : ℕ) := (n,b)::h
  have ex (s : List (ℕ × Bool)) (b : Bool) (t : Word) (p : Pad (pos s) t) :
      ∃ n, cyl (pos (next s b n)) ⊆ cyl t := by
    obtain ⟨n,rfl⟩ := hw t
    refine ⟨n,?_⟩
    change cyl (move (move (pos s) (w n)) (w (σ ((n,b)::s)))) ⊆ _
    rw [show move (pos s) (w n) = w n by unfold move; exact ite_eq_left p]
    exact (move_pad _ _).2
  obtain ⟨D,_,dd,play⟩ := plays pos next ex
  obtain ⟨x,hx,hd⟩ := dd.inter_open_nonempty _ (cyl_open (pos [])) (cyl_mem _)
  obtain ⟨y,hy⟩ := total x
  obtain ⟨h,h₀,hj⟩ := play [] y
  intro win
  exact win (h x) x y (h₀ x) (fun j => (hj x hd hx j).2.1) (fun j => (hj x hd hx j).1) hy

theorem selector (hw : Function.Surjective w) {τ : Second} (win : winsII w R τ) :
    ∃ (D : Set C) (u : C → C), IsGδ D ∧ Dense D ∧ ContinuousOn u D ∧ ∀ x ∈ D, R x (u x) := by
  let pos := afterII w τ
  let next (h : List ℕ) (_ : Bool) (n : ℕ) := n::h
  have ex (s : List ℕ) (b : Bool) (t : Word) (p : Pad (pos s) t) :
      ∃ n, cyl (pos (next s b n)) ⊆ cyl t := by
    obtain ⟨n,rfl⟩ := hw t
    refine ⟨n,?_⟩
    change cyl (move (move (pos s) (w n)) (w (τ (n::s)).1)) ⊆ _
    rw [show move (pos s) (w n) = w n by unfold move; exact ite_eq_left p]
    exact (move_pad _ _).2
  obtain ⟨D,gd,dd,play⟩ := plays pos next ex
  obtain ⟨h,h₀,hj⟩ := play [] (fun _ => false)
  have emp (x : C) : x ∈ cyl (pos []) := fun _ hi => False.elim (Nat.not_lt_zero _ hi)
  let u (x : C) : C := fun j => (τ (h x (j+1))).2
  refine ⟨D,u,gd,dd,?_,?_⟩
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro j
    apply (tendsto_const_nhds (x := u x j)).congr'
    filter_upwards [(hj x hx (emp x) (j+1)).2.2] with y hy
    unfold u
    rw [hy]
  · intro x hx
    exact win (h x) x (h₀ x) (fun j => (hj x hx (emp x) j).2.1)
      (fun j => (hj x hx (emp x) j).1)

theorem uniformize (hw : Function.Surjective w) (total : ∀ x, ∃ y, R x y)
    (det : Determined w R) :
    ∃ (D : Set C) (u : C → C), IsGδ D ∧ Dense D ∧ ContinuousOn u D ∧ ∀ x ∈ D, R x (u x) := by
  rcases det with ⟨σ,hσ⟩|⟨τ,hτ⟩
  · exact (first_loses hw total σ hσ).elim
  · exact selector hw hτ

/-- Exactly one game for the specified injection. -/
theorem lift (hw : Function.Surjective w) {E : Setoid C}
    {A : Set (Quotient E)} (i : Quotient E ↪ A)
    (det : Determined w (fun x y => Quotient.mk E y = (i (Quotient.mk E x)).val)) :
    ∃ (D : Set C) (u : C → C), IsGδ D ∧ Dense D ∧ ContinuousOn u D ∧
      (∀ x ∈ D, Quotient.mk E (u x) = (i (Quotient.mk E x)).val) ∧
      ∀ x ∈ D, ∀ y ∈ D, E.r x y ↔ E.r (u x) (u y) := by
  obtain ⟨D,u,gd,dd,cu,hu⟩ := uniformize hw (fun x => Quotient.exists_rep _) det
  refine ⟨D,u,gd,dd,cu,hu,?_⟩
  have eq (x y : C) : E.r x y ↔ Quotient.mk E x = Quotient.mk E y :=
    ⟨Quotient.sound,Quotient.exact⟩
  intro x hx y hy
  rw [eq x y, eq (u x) (u y),hu _ hx,hu _ hy,Subtype.val_inj,i.injective.eq_iff]

end LiftGame

end
end InvariantsUniversality.Chapter6.CM202

/-! ## Two countable tests for failure of a reduction -/

open Set Filter Topology
open InvariantsUniversality.Chapter4.HighTargets

namespace InvariantsUniversality.Chapter6.CM202
noncomputable section

namespace Test
open LiftGame

/- The only infinite data consulted at a node are entries of a table on
   finite words. Two output words code the two sides of the implication. -/
abbrev Sample := Word × Word × Word
abbrev Table := ℕ → Sample → Prop
abbrev Node := ℕ × ℕ × Sample × Sample

def tests (U : ℕ → Set C) (d : ℕ) := ⋂ i : Fin (d+1), U i

def table (U : ℕ → Set C) (f g : C → C) : Table := fun d s =>
  cyl s.1 ⊆ tests U d ∧ MapsTo f (cyl s.1 ∩ ⋂ i, U i) (cyl s.2.1) ∧
    MapsTo g (cyl s.1 ∩ ⋂ i, U i) (cyl s.2.2)

def pad (w : Word) := fill w.1 w.2

def Good (T : Table) (K d N : ℕ) (s t : Sample) : Prop :=
  d ≤ N ∧ T d s ∧ T d t ∧
  N ≤ s.2.1.1 ∧ N ≤ s.2.2.1 ∧ N ≤ t.2.1.1 ∧ N ≤ t.2.2.1 ∧
  band (pad s.2.1) (pad t.2.1) 0 N ≤ K ∧ d < band (pad s.2.2) (pad t.2.2) 0 N

def descent (T : Table) (K : ℕ) (a b : Node) : Prop :=
  b.1 < a.1 ∧ cyl a.2.2.1.1 ⊆ cyl b.2.2.1.1 ∧ cyl a.2.2.2.1 ⊆ cyl b.2.2.2.1 ∧
  Good T K b.1 b.2.1 b.2.2.1 b.2.2.2

theorem nested (w : ℕ → Word) (hn : ∀ i, cyl (w (i+1)) ⊆ cyl (w i)) :
    ∃ x, ∀ i, x ∈ cyl (w i) := by
  have cl (i : ℕ) : IsClosed (cyl (w i)) :=
    isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx =>
      (cyl_local _ x).mono fun _ hy h => hx (hy.mp h))
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => cyl (w i)) hn (fun i => cyl_mem _) (cl 0).isCompact cl
  exact ⟨x,mem_iInter.mp hx⟩

variable {U : ℕ → Set C} {f g : C → C}

theorem node_sound {K d N : ℕ} {s t : Sample}
    (h : Good (table U f g) K d N s t)
    {x y : C} (hx : x ∈ cyl s.1 ∩ ⋂ i, U i) (hy : y ∈ cyl t.1 ∩ ⋂ i, U i) :
    band (f x) (f y) 0 N ≤ K ∧ d < band (g x) (g y) 0 N := by
  obtain ⟨_,hs,ht,h₁,h₂,h₃,h₄,lo,hi⟩ := h
  rw [band_same (u := pad s.2.1) (v := pad t.2.1)
      (PiNat.cylinder_anti _ h₁ (hs.2.1 hx)) (PiNat.cylinder_anti _ h₃ (ht.2.1 hy)),
    band_same (u := pad s.2.2) (v := pad t.2.2)
      (PiNat.cylinder_anti _ h₂ (hs.2.2 hx)) (PiNat.cylinder_anti _ h₄ (ht.2.2 hy))]
  exact ⟨lo,hi⟩

theorem wellFounded_of_preserves
    (imp : ∀ x ∈ ⋂ i, U i, ∀ y ∈ ⋂ i, U i, harmonic.r (f x) (f y) → harmonic.r (g x) (g y))
    (K : ℕ) : WellFounded (descent (table U f g) K) := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨a,ha⟩
  have inc : StrictMono (fun i => (a i).1) := strictMono_nat_of_lt_succ fun i => (ha i).1
  obtain ⟨x,hx⟩ := nested (fun i => (a i).2.2.1.1) (fun i => (ha i).2.1)
  obtain ⟨y,hy⟩ := nested (fun i => (a i).2.2.2.1) (fun i => (ha i).2.2.1)
  have good (i : ℕ) := (ha i).2.2.2
  have dx : x ∈ ⋂ i, U i := mem_iInter.mpr fun i =>
    mem_iInter.mp ((good i).2.1.1 (hx i)) ⟨i,Nat.lt_succ_of_le (inc.id_le i)⟩
  have dy : y ∈ ⋂ i, U i := mem_iInter.mpr fun i =>
    mem_iInter.mp ((good i).2.2.1.1 (hy i)) ⟨i,Nat.lt_succ_of_le (inc.id_le i)⟩
  have b (i : ℕ) := node_sound (good i) ⟨hx i,dx⟩ ⟨hy i,dy⟩
  have h : harmonic.r (f x) (f y) := (harm_bounded _ _).mpr
    ⟨K,fun i => (band_mono _ _ le_rfl ((inc.id_le i).trans (good i).1)).trans (b i).1⟩
  obtain ⟨r,hr⟩ := (harm_bounded _ _).mp (imp x dx y dy h)
  obtain ⟨i,hi⟩ := exists_nat_gt r
  exact (not_lt.mpr (hr _)) ((hi.trans_le (Nat.cast_le.mpr (inc.id_le i))).trans (b i).2)

theorem sample_exists (ho : ∀ i, IsOpen (U i)) (cf : ContinuousOn f (⋂ i, U i))
    (cg : ContinuousOn g (⋂ i, U i)) {x : C} (hx : x ∈ ⋂ i, U i)
    {V : Set C} (hv : V ∈ 𝓝 x) (d N : ℕ) :
    ∃ w : Word, x ∈ cyl w ∧ cyl w ⊆ V ∧
      table U f g d (w, initial N (f x), initial N (g x)) := by
  have ht : tests U d ∈ 𝓝 x := (isOpen_iInter_of_finite fun i : Fin (d+1) => ho i).mem_nhds
    (mem_iInter.mpr fun i => mem_iInter.mp hx i)
  have grab (u : C → C) (cu : ContinuousOn u (⋂ i, U i)) :
      ∃ W ∈ 𝓝 x, MapsTo u (W ∩ ⋂ i, U i) (cyl (initial N (u x))) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ((cu x hx).preimage_mem_nhdsWithin
      ((cyl_open _).mem_nhds (by rw [cyl_initial]; exact PiNat.self_mem_cylinder _ _)))
  obtain ⟨A,ha,ma⟩ := grab f cf
  obtain ⟨B,hb,mb⟩ := grab g cg
  obtain ⟨l,hl⟩ := basic (inter_mem hv (inter_mem ht (inter_mem ha hb)))
  have sub : cyl (initial l x) ⊆ V ∩ (tests U d ∩ (A ∩ B)) := by rwa [cyl_initial]
  refine ⟨initial l x,?_,sub.trans inter_subset_left,fun _ h => (sub h).2.1,
    fun _ h => ma ⟨(sub h.1).2.2.1,h.2⟩,fun _ h => mb ⟨(sub h.1).2.2.2,h.2⟩⟩
  rw [cyl_initial]
  exact PiNat.self_mem_cylinder _ _

theorem preserves_of_wellFounded (ho : ∀ i, IsOpen (U i))
    (cf : ContinuousOn f (⋂ i, U i)) (cg : ContinuousOn g (⋂ i, U i))
    (wf : ∀ K, WellFounded (descent (table U f g) K))
    (x : C) (hx : x ∈ ⋂ i, U i) (y : C) (hy : y ∈ ⋂ i, U i)
    (h : harmonic.r (f x) (f y)) : harmonic.r (g x) (g y) := by
  by_contra bad
  obtain ⟨r,hr⟩ := (harm_bounded _ _).mp h
  obtain ⟨K,hK⟩ := exists_nat_gt r
  let B : Set Node := {a | x ∈ cyl a.2.2.1.1 ∧ y ∈ cyl a.2.2.2.1 ∧
    Good (table U f g) K a.1 a.2.1 a.2.2.1 a.2.2.2}
  have more (d : ℕ) {V W : Set C} (hv : V ∈ 𝓝 x) (hw : W ∈ 𝓝 y) :
      ∃ a ∈ B, a.1 = d ∧ cyl a.2.2.1.1 ⊆ V ∧ cyl a.2.2.2.1 ⊆ W := by
    have unb := mt (harm_bounded _ _).mpr bad
    push Not at unb
    obtain ⟨l,hl⟩ := unb d
    let N := max d l
    obtain ⟨s,xs,vs,hs⟩ := sample_exists ho cf cg hx hv d N
    obtain ⟨t,yt,wt',ht⟩ := sample_exists ho cf cg hy hw d N
    let a : Node := (d,N,(s,initial N (f x),initial N (g x)),(t,initial N (f y),initial N (g y)))
    refine ⟨a,⟨xs,yt,le_max_left _ _,hs,ht,le_rfl,le_rfl,le_rfl,le_rfl,?_,?_⟩,rfl,vs,wt'⟩
    · change band (fill N (key N (f x))) (fill N (key N (f y))) 0 N ≤ (K : ℝ)
      rw [band_same (fill_key _ _) (fill_key _ _)]
      exact (hr _).trans hK.le
    · change (d : ℝ) < band (fill N (key N (g x))) (fill N (key N (g y))) 0 N
      rw [band_same (fill_key _ _) (fill_key _ _)]
      exact hl.trans_le (band_mono _ _ le_rfl (le_max_right _ _))
  obtain ⟨z,hz,_⟩ := more 0 univ_mem univ_mem
  obtain ⟨a,ha,hm⟩ := (wf K).has_min B ⟨z,hz⟩
  obtain ⟨b,hb,h₁,h₂,h₃⟩ := more (a.1+1)
    ((cyl_open _).mem_nhds ha.1) ((cyl_open _).mem_nhds ha.2.1)
  exact hm b hb ⟨by omega,h₂,h₃,ha.2.2⟩

theorem reduction_iff (ho : ∀ i, IsOpen (U i)) (cu : ContinuousOn f (⋂ i, U i)) :
    (∀ x ∈ ⋂ i, U i, ∀ y ∈ ⋂ i, U i, harmonic.r x y ↔ harmonic.r (f x) (f y)) ↔
      (∀ K, WellFounded (descent (table U id f) K)) ∧
      (∀ K, WellFounded (descent (table U f id) K)) := by
  constructor
  · intro h
    exact ⟨wellFounded_of_preserves (fun x hx y hy => (h x hx y hy).mp),
      wellFounded_of_preserves (fun x hx y hy => (h x hx y hy).mpr)⟩
  · rintro ⟨a,b⟩ x hx y hy
    exact ⟨preserves_of_wellFounded ho continuousOn_id cu a _ hx _ hy,
      preserves_of_wellFounded ho cu continuousOn_id b _ hx _ hy⟩

end Test

end
end InvariantsUniversality.Chapter6.CM202

/-! ## Prefix tests and the lifted compact copy -/

open Set Filter Topology
open InvariantsUniversality.Chapter4.HighTargets

namespace InvariantsUniversality.Chapter6.CM202
noncomputable section

open LiftGame

theorem enum_words : ∃ w : ℕ → Word, Function.Surjective w :=
  @exists_surjective_nat Word ⟨emptyWord⟩ _

/-- Every branch and its image are determined by countably many finite words.
The compact containment test can be checked on the same finite inputs. -/
theorem Blocks.test_range {m : ℕ → ℕ} {g : C → C} (h : Blocks m g)
    {K : Set C} (hk : IsClosed K) :
    range g ⊆ K ↔ ∀ n (s : Fin n → Bool), ∃ y ∈ K, key (m n) y = wordTree m g n s := by
  constructor
  · exact fun sub n s => ⟨g (fill n s),sub (mem_range_self _),rfl⟩
  · rintro hit _ ⟨x,rfl⟩
    by_contra bad
    obtain ⟨n,hn⟩ := basic (hk.isOpen_compl.mem_nhds bad)
    obtain ⟨y,hy,eq⟩ := hit n (key n x)
    rw [h.tree] at eq
    exact hn (show y ∈ PiNat.cylinder (g x) n from
      fun i hi => congrFun eq ⟨i,hi.trans_le (h.inc.id_le _)⟩) hy

theorem Blocks.test_dist {m : ℕ → ℕ} {g : C → C} (h : Blocks m g) (n : ℕ)
    (s t : Fin (n+1) → Bool) :
    |band (fill _ (wordTree m g (n+1) s)) (fill _ (wordTree m g (n+1) t))
      (m n) (m (n+1)) - (if s (Fin.last n) ≠ t (Fin.last n) then wt n else 0)| < err n / 2 := by
  unfold wordTree
  rw [band_same (fill_key _ _) (fill_key _ _)]
  have d := h.dist n (fill _ s) (fill _ t)
  simp only [toll,fill, Nat.lt_succ_self, dite_true] at d
  exact d

/-- A concrete game-to-compact-set implication for the given injection.
The game premise concerns only this injection, with no global AD assumption. -/
theorem compact_from_game {w : ℕ → Word} (hw : Function.Surjective w)
    {A : Set X₂} (i : X₂ ↪ A)
    (det : Determined w (fun x y => cls y = (i (cls x)).val)) :
    ∃ (D : Set C) (u : C → C), ∃ a p m g,
      IsGδ D ∧ MeasurableSet D ∧ D ∈ residual C ∧ ContinuousOn u D ∧
      (∀ x ∈ D, cls (u x) = (i (cls x)).val) ∧
      Blocks a p ∧ range p ⊆ D ∧ (∀ n, Marker (a n) (a (n+1)) n p) ∧
      Continuous (u ∘ p) ∧ (∀ x y, harmonic.r x y ↔ harmonic.r (u (p x)) (u (p y))) ∧
      IsCompact (range (u ∘ p)) ∧ range (u ∘ p) ⊆ cls ⁻¹' A ∧
      Blocks m g ∧ range g ⊆ range (u ∘ p) ∧ (∀ x, cls (g x) ∈ A) ∧
      ∀ x y, harmonic.r x y ↔ harmonic.r (g x) (g y) := by
  obtain ⟨D,u,gd,dd,cu,hu,_⟩ := LiftGame.lift (E := harmonic) hw i det
  have dr : D ∈ residual C := mem_residual.mpr ⟨D,Subset.rfl,gd,dd⟩
  obtain ⟨a,p,m,g,r⟩ := lifted_compact i dr cu hu
  exact ⟨D,u,a,p,m,g,gd,gd.measurableSet,dr,cu,hu,r⟩

end
end InvariantsUniversality.Chapter6.CM202

/-! ## Bounded changes of representatives and permutation symmetry -/

open Set Filter Topology
open InvariantsUniversality.Chapter4.HighTargets

namespace InvariantsUniversality.Chapter6.CM202
noncomputable section

abbrev Idx := Fin 3
abbrev Triple := Idx → C

def oddAt (x : Triple) (i : Idx) (n : ℕ) := ∀ j, j ≠ i → x i n ≠ x j n

open scoped Classical in
def oddToll (x : Triple) (i : Idx) (n : ℕ) := if oddAt x i n then wt n else 0

def oddMass (x : Triple) (i : Idx) (N : ℕ) := ∑ n ∈ Finset.range N, oddToll x i n
def totalMass (x : Triple) (N : ℕ) := ∑ i, oddMass x i N

def Frequencies (x : Triple) (p : Idx → ℝ) : Prop :=
  Tendsto (totalMass x) atTop atTop ∧
  ∀ i, Tendsto (fun N => oddMass x i N / totalMass x N) atTop (𝓝 (p i))

def Shows (x : Triple) (t : ℝ) : Prop := ∃ p, Frequencies x p ∧ IsGreatest (range p) t

def Drift (a b : ℕ → ℝ) : Prop := ∃ K : ℝ, ∀ n, |a n - b n| ≤ K

theorem Drift.diverges {a b : ℕ → ℝ} (d : Drift a b) (h : Tendsto a atTop atTop) :
    Tendsto b atTop atTop := by
  obtain ⟨K,hK⟩ := d
  apply tendsto_atTop.mpr
  intro r
  filter_upwards [h.eventually (eventually_ge_atTop (r+K))] with n hn
  change r+K ≤ a n at hn
  linarith [(abs_le.mp (hK n)).2]

theorem Drift.scaled {a b w : ℕ → ℝ} (d : Drift a b) (h : Tendsto w atTop atTop) :
    Tendsto (fun n => (b n - a n) / w n) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := d
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := K)).div_atTop h) (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with n hn
  change 0 < w n at hn
  change |(b n - a n) / w n| ≤ _
  rw [abs_div,abs_of_pos hn,abs_sub_comm]
  exact div_le_div_of_nonneg_right (hK n) hn.le

theorem Drift.frac {a b v w : ℕ → ℝ} {p : ℝ} (d : Drift a b) (e : Drift v w)
    (h : Tendsto v atTop atTop) (ha : Tendsto (fun n => a n / v n) atTop (𝓝 p)) :
    Tendsto (fun n => b n / w n) atTop (𝓝 p) := by
  have num := ha.add (d.scaled h)
  have den := (tendsto_const_nhds (x := (1:ℝ))).add (e.scaled h)
  have r := num.div den (by norm_num)
  rw [add_zero,add_zero,div_one] at r
  apply r.congr'
  filter_upwards [h.eventually (eventually_gt_atTop 0),
    (e.diverges h).eventually (eventually_gt_atTop 0)] with n hv hw
  change 0 < v n at hv
  change 0 < w n at hw
  change (a n / v n + (b n - a n) / v n) / (1 + (w n - v n) / v n) = _
  rw [← add_div, add_sub_cancel, show 1 + (w n - v n) / v n = w n / v n by
    field_simp; ring]
  field_simp

variable {x y : Triple}

theorem odd_change (x y : Triple) (i : Idx) (n : ℕ) :
    |oddToll x i n - oddToll y i n| ≤ ∑ j, toll (x j) (y j) n := by
  have nn (j : Idx) (_ : j ∈ (Finset.univ : Finset Idx)) := toll_nn (x j) (y j) n
  by_cases h : ∀ j, x j n = y j n
  · have eq : oddAt x i n ↔ oddAt y i n := by simp only [oddAt,h]
    have he : oddToll x i n = oddToll y i n := by
      unfold oddToll
      by_cases a : oddAt x i n
      · rw [ite_eq_left a,ite_eq_left (eq.mp a)]
      · rw [ite_eq_right a,ite_eq_right (mt eq.mpr a)]
    rw [he,sub_self,abs_zero]
    exact Finset.sum_nonneg nn
  · push Not at h
    obtain ⟨j,hj⟩ := h
    apply le_trans _ (Finset.single_le_sum nn (Finset.mem_univ j))
    rw [toll,ite_eq_left hj]
    unfold oddToll
    split_ifs <;> simp [abs_of_pos (wt_pos n),(wt_pos n).le]

theorem odd_drift (h : ∀ j, harmonic.r (x j) (y j)) (i : Idx) :
    Drift (oddMass x i) (oddMass y i) := by
  choose K hK using fun j => (harm_bounded _ _).mp (h j)
  refine ⟨∑ j, K j, fun N => ?_⟩
  unfold oddMass
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (Finset.sum_le_sum fun n _ => odd_change x y i n)
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => by simpa only [band_zero] using hK j N

theorem total_drift (h : ∀ j, harmonic.r (x j) (y j)) :
    Drift (totalMass x) (totalMass y) := by
  choose K hK using fun j => odd_drift h j
  refine ⟨∑ j, K j, fun N => ?_⟩
  unfold totalMass
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hK i N)

theorem Frequencies.change {p : Idx → ℝ} (h : Frequencies x p)
    (e : ∀ j, harmonic.r (x j) (y j)) : Frequencies y p :=
  ⟨(total_drift e).diverges h.1,fun i => (odd_drift e i).frac (total_drift e) h.1 (h.2 i)⟩

theorem odd_perm (x : Triple) (e : Equiv.Perm Idx) (i : Idx) (n : ℕ) :
    oddMass (x ∘ e) i n = oddMass x (e i) n := by
  apply Finset.sum_congr rfl
  intro j _
  have a : oddAt (x ∘ e) i j ↔ oddAt x (e i) j := by
    constructor
    · intro h k hk
      obtain ⟨l,rfl⟩ := e.surjective k
      exact h l (mt (congrArg e) hk)
    · intro h k hk
      exact h (e k) (fun eq => hk (e.injective eq))
  unfold oddToll
  by_cases b : oddAt (x ∘ e) i j
  · rw [ite_eq_left b,ite_eq_left (a.mp b)]
  · rw [ite_eq_right b,ite_eq_right (mt a.mpr b)]

theorem Shows.perm {t : ℝ} (h : Shows x t) (e : Equiv.Perm Idx) : Shows (x ∘ e) t := by
  obtain ⟨p,hp,gm⟩ := h
  have eq : totalMass (x ∘ e) = totalMass x := by
    funext n
    simp only [totalMass,odd_perm]
    exact Equiv.sum_comp e (fun i => oddMass x i n)
  refine ⟨p ∘ e,⟨eq.symm ▸ hp.1,?_⟩,?_⟩
  · intro i
    simp only [odd_perm,eq]
    exact hp.2 (e i)
  · rwa [e.surjective.range_comp]

theorem Shows.unique {s t : ℝ} (h : Shows x s) (k : Shows x t) : s = t := by
  obtain ⟨p,hp,gm⟩ := h
  obtain ⟨q,hq,gn⟩ := k
  have e : p = q := funext fun i => tendsto_nhds_unique (hp.2 i) (hq.2 i)
  exact gm.unique (e.symm ▸ gn)

theorem Shows.change {t : ℝ} (h : Shows x t) (e : ∀ j, harmonic.r (x j) (y j)) :
    Shows y t := by
  obtain ⟨p,hp,gm⟩ := h
  exact ⟨p,hp.change e,gm⟩

end
end InvariantsUniversality.Chapter6.CM202

/-! ## Unordered color and distinctness -/

open Set Filter Topology
open InvariantsUniversality.Chapter4.HighTargets

namespace InvariantsUniversality.Chapter6.CM202
noncomputable section

open Cardinal

def parameter (x : C) : ℝ := 1/2 + cantorFunction (1/3) x / 8

theorem parameter_mem (x : C) : parameter x ∈ Icc (1/2 : ℝ) (3/4) := by
  have nn : 0 ≤ cantorFunction (1/3) x :=
    tsum_nonneg fun _ => cantorFunctionAux_nonneg (by norm_num)
  have top : cantorFunction (1/3) x ≤ cantorFunction (1/3) (fun _ => true) :=
    cantorFunction_le (by norm_num) (by norm_num) (fun _ _ => rfl)
  have v : cantorFunction (1/3) (fun _ => true) = 3/2 := by
    simp only [cantorFunction,cantorFunctionAux,Bool.cond_true]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [v] at top
  unfold parameter
  exact ⟨by linarith,by linarith⟩

theorem parameter_inj : Function.Injective parameter := by
  intro x y he
  unfold parameter at he
  exact cantorFunction_injective (c := 1/3) (by norm_num) (by norm_num) (by linarith)

def baseColor := cls (fun _ => false)

open scoped Classical in
def decode (t : ℝ) : X₂ :=
  if h : ∃ x, parameter x = t then cls h.choose else baseColor

theorem decode_parameter (x : C) : decode (parameter x) = cls x := by
  have h : ∃ y, parameter y = parameter x := ⟨x,rfl⟩
  unfold decode
  rw [dite_eq_left h,parameter_inj h.choose_spec]

theorem decode_onto : SurjOn decode (Icc (1/2) (3/4)) univ := by
  intro a _
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  exact ⟨parameter x,parameter_mem x,decode_parameter x⟩

def classes (x : Triple) := range (cls ∘ x)
def Distinct (x : Triple) := Function.Injective (cls ∘ x)

theorem reorder {x y : Triple} (hx : Distinct x) (hy : Distinct y) (eq : classes x = classes y) :
    ∃ e : Equiv.Perm Idx, ∀ j, harmonic.r ((x ∘ e) j) (y j) := by
  have h (j : Idx) : ∃ k, cls (x k) = cls (y j) :=
    eq.symm.subset (show cls (y j) ∈ classes y from mem_range_self j)
  choose e he using h
  have inj : Function.Injective e := by
    intro j k hj
    apply hy
    exact (he j).symm.trans ((congrArg (cls ∘ x) hj).trans (he k))
  have sur : Function.Surjective e := by
    intro j
    obtain ⟨k,hk⟩ := eq.subset (show cls (x j) ∈ classes x from mem_range_self j)
    exact ⟨k,hx ((he k).trans hk)⟩
  exact ⟨Equiv.ofBijective e ⟨inj,sur⟩,fun j => (cls_eq _ _).mp (he j)⟩

theorem unordered_stat {x y : Triple} (hx : Distinct x) (hy : Distinct y)
    (eq : classes x = classes y) {s : ℝ} : Shows x s ↔ Shows y s := by
  obtain ⟨e,he⟩ := reorder hx hy eq
  obtain ⟨d,hd⟩ := reorder hy hx eq.symm
  exact ⟨fun h => (h.perm e).change he,fun h => (h.perm d).change hd⟩

def valid (B : Set X₂) (t : ℝ) : Prop :=
  t ∈ Icc (1/2 : ℝ) (3/4) ∧ ∃ x, Distinct x ∧ classes x = B ∧ Shows x t

open scoped Classical in
def color (B : Set X₂) : X₂ :=
  if h : ∃ t, valid B t then decode h.choose else baseColor

theorem read_color {x : Triple} (hx : Distinct x) {t : ℝ}
    (ht : t ∈ Icc (1/2 : ℝ) (3/4)) (hs : Shows x t) : color (classes x) = decode t := by
  have h : ∃ u, valid (classes x) u := ⟨t,ht,x,hx,rfl,hs⟩
  obtain ⟨y,hy,eq,hs'⟩ := h.choose_spec.2
  unfold color
  rw [dite_eq_left h,((unordered_stat hy hx eq).mp hs').unique hs]

theorem read_default {x : Triple} (hx : Distinct x)
    (h : ¬ ∃ t ∈ Icc (1/2 : ℝ) (3/4), Shows x t) : color (classes x) = baseColor := by
  apply dite_eq_right
  rintro ⟨t,ht,y,hy,eq,hs⟩
  exact h ⟨t,ht,(unordered_stat hy hx eq).mp hs⟩

theorem Frequencies.distinct {x : Triple} {p : Idx → ℝ} (h : Frequencies x p)
    (pos : ∀ i, 0 < p i) : Distinct x := by
  intro i j eq
  by_contra ne
  obtain ⟨K,hK⟩ := (harm_bounded _ _).mp ((cls_eq _ _).mp eq)
  have d : Drift (fun _ => 0) (oddMass x i) := by
    refine ⟨K,fun N => ?_⟩
    rw [zero_sub,abs_neg]
    apply le_trans _ (hK N)
    rw [oddMass,band_zero]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro n _
    unfold oddToll
    split
    · next a => rw [toll,ite_eq_left (a j (Ne.symm ne)),abs_of_pos (wt_pos _)]
    · rw [abs_zero]
      exact toll_nn _ _ _
  have t := d.scaled h.1
  simp only [sub_zero] at t
  exact (pos i).ne' (tendsto_nhds_unique (h.2 i) t)

def proportions (t : ℝ) (i : Idx) : ℝ := if i = 0 then t else (1-t)/2

theorem read_proportions {x : Triple} {t : ℝ} (ht : t ∈ Icc (1/2 : ℝ) (3/4))
    (h : Frequencies x (proportions t)) :
    Distinct x ∧ (classes x).ncard = 3 ∧ color (classes x) = decode t := by
  obtain ⟨l,r⟩ := ht
  have hd := h.distinct (fun i => by unfold proportions; split <;> linarith)
  have gm : IsGreatest (range (proportions t)) t := by
    refine ⟨⟨0,by simp [proportions]⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    unfold proportions
    split <;> linarith
  refine ⟨hd,?_,read_color hd ⟨l,r⟩ ⟨_,h,gm⟩⟩
  rw [classes,ncard_range_of_injective hd]
  simp [Idx]

def ternaryColor (s : {s : Set X₂ // s.ncard = 3}) := color s.val
def finiteColor (s : {s : Set X₂ // s.Finite}) := color s.val

end
end InvariantsUniversality.Chapter6.CM202

/-! ## Explicit finite words, marker masses and the frequency interface -/

open Set Filter Topology
open InvariantsUniversality.Chapter4.HighTargets

namespace InvariantsUniversality.Chapter6.CM202
noncomputable section

theorem Blocks.coherent {m : ℕ → ℕ} {g : C → C} (h : Blocks m g)
    {k l : ℕ} (kl : k ≤ l) (s : Fin l → Bool) (i : Fin (m k)) :
    wordTree m g k (fun j => s (Fin.castLE kl j)) i =
      wordTree m g l s (Fin.castLE (h.inc.monotone kl) i) := by
  have eq : (fun j => s (Fin.castLE kl j)) = key k (fill l s) := by
    funext j
    simp [key,fill,j.isLt.trans_le kl]
    rfl
  rw [eq,h.tree]
  rfl

theorem Blocks.marker_mass {m : ℕ → ℕ} {g : C → C} (h : Blocks m g)
    (hm : ∀ n, Marker (m n) (m (n+1)) n g) (n : ℕ) :
    ∃ a b, m n ≤ a ∧ a < b ∧ b ≤ m (n+1) ∧
      |(∑ i ∈ Finset.Ico a b, wt i) - 1 / ((n : ℝ) + 1)| < (1/2 : ℝ)^(n+3) := by
  obtain ⟨a,b,ma,ab,bM,eq⟩ := hm n
  let x : C := fun _ => false
  let y : C := fun _ => true
  have sum : band (g x) (g y) (m n) (m (n+1)) = ∑ i ∈ Finset.Ico a b, wt i := by
    unfold band
    refine Eq.trans (Finset.sum_subset (Finset.Ico_subset_Ico ma bM) ?_).symm ?_
    · intro i hi hn
      obtain ⟨il,ir⟩ := Finset.mem_Ico.mp hi
      have no : ¬ (g x i ≠ g y i) := fun ne =>
        hn (Finset.mem_Ico.mpr ((eq x y i il ir).mp ne).2)
      rw [toll,ite_eq_right no]
    · apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨il,ir⟩ := Finset.mem_Ico.mp hi
      rw [toll,ite_eq_left ((eq x y i (ma.trans il) (ir.trans_le bM)).mpr
        ⟨by simp [x,y],il,ir⟩)]
  refine ⟨a,b,ma,ab,bM,?_⟩
  have d := h.dist n x y
  rw [sum,toll,ite_eq_left (show x n ≠ y n by simp [x,y])] at d
  change |(∑ i ∈ Finset.Ico a b, wt i) - wt n| < (1/2 : ℝ)^(n+2+1)
  rw [pow_succ,← div_eq_mul_one_div]
  exact d

open LiftGame

/-- Position n represents the manuscript's stage k = n+1. -/
def selected (t : ℝ) (n : ℕ) : Idx :=
  if ⌊t * n⌋₊ < ⌊t * ((n : ℝ)+1)⌋₊ then 0
  else if (n+1 - ⌊t * ((n : ℝ)+1)⌋₊) % 2 = 1 then 1 else 2

def input (t : ℝ) (i : Idx) : C := fun n => decide (selected t n = i)

def output (g : C → C) (t : ℝ) : Triple := g ∘ input t

theorem output_in {A : Set X₂} {g : C → C} (hg : ∀ x, cls (g x) ∈ A) (t : ℝ) :
    classes (output g t) ⊆ A := by
  rintro _ ⟨i,rfl⟩
  exact hg (input t i)

/-- Pointwise interface to the frequency calculation. No assertion here
   about the existence of that arithmetic result or an internal strategy. -/
theorem realize {A : Set X₂} {g : C → C} (hg : ∀ x, cls (g x) ∈ A)
    {t : ℝ} (ht : t ∈ Icc (1/2 : ℝ) (3/4))
    (lim : Frequencies (output g t) (proportions t)) :
    ∃ B : Set X₂, B ⊆ A ∧ ∃ (n : B.ncard = 3) (h : B.Finite),
      ternaryColor ⟨B,n⟩ = decode t ∧ finiteColor ⟨B,h⟩ = decode t := by
  obtain ⟨_,hn,eq⟩ := read_proportions ht lim
  exact ⟨classes (output g t),output_in hg t,hn,finite_range _,eq,eq⟩

theorem test_code (T : Test.Table) (e : (ℕ × Test.Sample) ↪ ℕ) :
    ∃ r : C, ∀ d s, T d s ↔ r (e (d,s)) = true := by
  classical
  refine ⟨fun n => decide (∃ p, e p = n ∧ T p.1 p.2),?_⟩
  intro d s
  rw [decide_eq_true_eq]
  exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨p,hp,ht⟩ => by cases e.injective hp; exact ht⟩

/-- The tables are indexed by ordinary natural numbers and finite words. -/
theorem table_index : Nonempty ((ℕ × Test.Sample) ↪ ℕ) :=
  (countable_iff_nonempty_embedding).mp inferInstance

/-- A single family for the specified injection, with both directions of
    the actual reduction test and one fixed compact range for all parameters. -/
theorem family_from_game {w : ℕ → Word} (hw : Function.Surjective w)
    {A : Set X₂} (i : X₂ ↪ A) (det : Determined w (fun x y => cls y = (i (cls x)).val)) :
    ∃ (U : ℕ → Set C) (u : C → C), ∃ a p m g,
      (∀ n, IsOpen (U n)) ∧ (⋂ n, U n) ∈ residual C ∧ ContinuousOn u (⋂ n, U n) ∧
      (∀ x ∈ ⋂ n, U n, cls (u x) = (i (cls x)).val) ∧
      (∀ K, WellFounded (Test.descent (Test.table U id u) K)) ∧
      (∀ K, WellFounded (Test.descent (Test.table U u id) K)) ∧
      Blocks a p ∧ range p ⊆ ⋂ n, U n ∧ (∀ n, Marker (a n) (a (n+1)) n p) ∧
      IsCompact (range (u ∘ p)) ∧ range (u ∘ p) ⊆ cls ⁻¹' A ∧
      Blocks m g ∧ range g ⊆ range (u ∘ p) ∧
      (∀ x y, harmonic.r x y ↔ harmonic.r (g x) (g y)) ∧
      (∀ x, cls (g x) ∈ A) ∧ ∀ t, classes (output g t) ⊆ A := by
  obtain ⟨D,u,a,p,m,g,gd,_,dr,cu,hu,ha,sp,mark,_,_,kc,sub,hg,sg,hA,red⟩ :=
    compact_from_game hw i det
  obtain ⟨U,ho,rfl⟩ := gd.eq_iInter_nat
  have r (x : C) (hx : x ∈ ⋂ n, U n) (y : C) (hy : y ∈ ⋂ n, U n) :
      harmonic.r x y ↔ harmonic.r (u x) (u y) := by
    rw [← cls_eq,← cls_eq,hu x hx,hu y hy,Subtype.val_inj,i.injective.eq_iff]
  obtain ⟨l,b⟩ := (Test.reduction_iff ho cu).mp r
  exact ⟨U,u,a,p,m,g,ho,dr,cu,hu,l,b,ha,sp,mark,kc,sub,hg,sg,red,hA,output_in hA⟩

end
end InvariantsUniversality.Chapter6.CM202
