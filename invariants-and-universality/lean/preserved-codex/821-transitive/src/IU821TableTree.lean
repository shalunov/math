import IU821Codec

noncomputable section
namespace IU821Internal
open Set Function Filter MeasureTheory Topology TopologicalSpace
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators

def response (p : ℕ → ℕ) (x : Tape) (i : ℕ) := Lookup.read (getTable (p i)) x

def decodedBans (p : ℕ → ℕ) (x : Tape) : ℕ → ClopenCode := readBan ∘ response p x

def readsAt (s : SelectionMeasureI) (ε : ℕ → ℝ≥0∞) (p : ℕ → ℕ) (n : ℕ) : Set Tape :=
  {x | fairHaar (decodedBans p x n).carrier ≤ ε n ∧
    x n = (measureSelectionBits s (decodedBans p x) n).1}

def approximant (s : SelectionMeasureI) (ε : ℕ → ℝ≥0∞) (p : ℕ → ℕ) (n : ℕ) : Set Tape :=
  ⋂ i : Fin n, readsAt s ε p i.val

def plot (s : SelectionMeasureI) (ε : ℕ → ℝ≥0∞) (p : ℕ → ℕ) : Set Tape :=
  ⋂ n, approximant s ε p n

variable {s : SelectionMeasureI} {ε : ℕ → ℝ≥0∞} {p q : ℕ → ℕ} {x : Tape}

theorem mem_approx {n : ℕ} : x ∈ approximant s ε p n ↔ ∀ i < n, x ∈ readsAt s ε p i :=
  ⟨fun h i hi => mem_iInter.mp h ⟨i,hi⟩,
   fun h => mem_iInter.mpr fun i => h i i.isLt⟩

theorem plot_iff : x ∈ plot s ε p ↔
    measureLegalBans ε (decodedBans p x) ∧ x = firstTape s (decodedBans p x) := by
  constructor
  · intro h
    have ok (n : ℕ) := mem_approx.mp (mem_iInter.mp h (n+1)) n n.lt_succ_self
    exact ⟨fun n => (ok n).1,funext fun n => (ok n).2⟩
  · rintro ⟨legal,read⟩
    exact mem_iInter.mpr fun _ => mem_approx.mpr fun i _ => ⟨legal i,congrFun read i⟩

theorem response_continuous (p : ℕ → ℕ) (i : ℕ) : Continuous (fun x => response p x i) := by
  let d := getTable (p i)
  have c : Continuous d.2 := continuous_of_discreteTopology
  exact c.comp (continuous_pi fun j => continuous_apply (j : ℕ))

theorem approx_closed (s : SelectionMeasureI) (ε : ℕ → ℝ≥0∞) (p : ℕ → ℕ) (n : ℕ) :
    IsClosed (approximant s ε p n) := by
  refine isClosed_iInter fun i => ?_
  have legal : IsClosed {x | fairHaar (decodedBans p x i).carrier ≤ ε i} :=
    (isClosed_discrete {k | fairHaar (readBan k).carrier ≤ ε i}).preimage
      (response_continuous p i)
  let u := fun x j => Encodable.encode (readBan (response p x j))
  have uc : Continuous u := continuous_pi fun j =>
    (continuous_of_discreteTopology (f:=fun k => Encodable.encode (readBan k))).comp
      (response_continuous p j)
  have e (x : Tape) : decodedBans p x = enumBanCode ∘ u x :=
    funext fun _ => (enumBanCode_encode _).symm
  apply legal.inter
  apply isClosed_eq (continuous_apply i.val)
  simp_rw [e]
  exact (continuous_measureSelectionBits s i).fst.comp uc

theorem plot_compact (s : SelectionMeasureI) (ε : ℕ → ℝ≥0∞) (p : ℕ → ℕ) :
    IsCompact (plot s ε p) := (isClosed_iInter (approx_closed s ε p)).isCompact

theorem approx_mono (s : SelectionMeasureI) (ε : ℕ → ℝ≥0∞) (p : ℕ → ℕ) :
    Antitone (approximant s ε p) :=
  fun _ _ mn _ hx => mem_approx.mpr fun i hi => mem_approx.mp hx i (hi.trans_le mn)

theorem plot_mass {δ : ℝ≥0∞} :
    δ ≤ fairHaar (plot s ε p) ↔ ∀ n, δ ≤ fairHaar (approximant s ε p n) := by
  unfold plot
  rw [(approx_mono s ε p).measure_iInter
    (fun n => (approx_closed s ε p n).measurableSet.nullMeasurableSet)
    ⟨0,measure_ne_top _ _⟩,le_iInf_iff]

/-- The level test depends only on the specified table prefix. -/
theorem approx_prefix (s : SelectionMeasureI) (ε : ℕ → ℝ≥0∞) {n : ℕ}
    (h : ∀ i < n, p i = q i) :
    approximant s ε p n = approximant s ε q n := by
  apply iInter_congr
  intro i
  ext x
  have eq (j : ℕ) (hj : j < n) : decodedBans p x j = decodedBans q x j := by
    simp only [decodedBans,comp_apply,response,h j hj]
  have bits : measureSelectionBits s (decodedBans p x) i =
      measureSelectionBits s (decodedBans q x) i :=
    congrArg (s i) (funext fun j => eq j (j.isLt.trans i.isLt))
  simp only [readsAt,mem_ofPred_eq,bits,eq _ i.isLt]

def tableTree (s : SelectionMeasureI) (ε : ℕ → ℝ≥0∞) (δ : ℝ≥0∞) : Z :=
  ZFSet.range (fun k : {a : List ℕ //
    ∃ p : ℕ → ℕ, a = before p a.length ∧ δ ≤ fairHaar (approximant s ε p a.length)} =>
    listCode k.val)

theorem tableTree_words (s : SelectionMeasureI) (ε : ℕ → ℝ≥0∞) (δ : ℝ≥0∞) :
    Words (tableTree s ε δ) := by
  intro t ht
  obtain ⟨a,e⟩ := ZFSet.mem_range.mp ht
  exact ⟨a.val,e.symm⟩

theorem code_ext {w : List ℕ} {n : ℕ} (h : listCode w ⊆ listCode (before p n)) :
    w.length ≤ n ∧ w = before p w.length := by
  have step (i : ℕ) (hi : i < w.length) : i < n ∧ p i = w[i] :=
    before_digit.mp (h (digit_mem.mpr ⟨hi,rfl⟩))
  constructor
  · by_contra! lt
    exact (lt_irrefl _) (step _ lt).1
  · apply List.ext_getElem
    · simp [before]
    · intro i h₁ h₂
      simpa [before] using (step i h₁).2.symm

theorem tableTree_closed (s : SelectionMeasureI) (ε : ℕ → ℝ≥0∞) (δ : ℝ≥0∞) :
    ∀ t ∈ tableTree s ε δ, ∀ w, listCode w ⊆ t → listCode w ∈ tableTree s ε δ := by
  intro t ht w sub
  obtain ⟨⟨a,p,e,m⟩,rfl⟩ := ZFSet.mem_range.mp ht
  change listCode w ⊆ listCode a at sub
  rw [e] at sub
  obtain ⟨le,eq⟩ := code_ext sub
  exact ZFSet.mem_range.mpr ⟨⟨w,p,eq,m.trans (measure_mono (approx_mono _ _ _ le))⟩,rfl⟩

theorem tableTree_branch {δ : ℝ≥0∞} : (∀ n, listCode (before p n) ∈ tableTree s ε δ) ↔
    δ ≤ fairHaar (plot s ε p) := by
  rw [plot_mass]
  constructor
  · intro h n
    obtain ⟨⟨a,q,e,m⟩,eq⟩ := ZFSet.mem_range.mp (h n)
    change listCode a = listCode (before p n) at eq
    rw [e] at eq
    have h₁ := (code_ext (show listCode (before p n) ⊆ listCode (before q a.length) from
      fun _ y => eq.symm ▸ y)).1
    have h₂ := (code_ext (show listCode (before q a.length) ⊆ listCode (before p n) from
      fun _ y => eq ▸ y)).1
    simp only [before,List.length_ofFn] at h₁ h₂
    have l := le_antisymm h₂ h₁
    have hpq : ∀ i < n, p i = q i := by
      intro i hi
      have he : ZFSet.pair (IU1082.nat i) (IU1082.nat (p i)) ∈ listCode (before p n) := before_digit.mpr ⟨hi,rfl⟩
      rw [← eq] at he
      exact (before_digit.mp he).2.symm
    rw [approx_prefix s ε hpq,← l]
    exact m
  · intro h n
    refine ZFSet.mem_range.mpr ⟨⟨before p n,p,?_,?_⟩,rfl⟩
    · simp [before]
    · simpa only [before,List.length_ofFn] using h n

theorem positive_internal_plot {M : Z} (z : ZFModel M) (pos : ∀ n, 0 < ε n)
    (avoid : FiniteAvoidance s ε)
    (resident : ∀ k : ℕ, tableTree s ε ((2⁻¹ : ℝ≥0∞)^k) ∈ M) :
    ∃ p, playIn M p ∧ IsCompact (plot s ε p) ∧ fairHaar (plot s ε p) ≠ 0 := by
  obtain ⟨K,v,_,mass,hv⟩ := blank_tail_compact_tables pos avoid
  let p := fun n => saveTable (recode (v n))
  have sub : K ⊆ plot s ε p := by
    intro x hx
    apply plot_iff.mpr
    have e : decodedBans p x = enumBanCode ∘ (fun i => Lookup.read (v i) x) :=
      funext fun i => recode_read (v i) x
    rw [e]
    exact hv x hx
  obtain ⟨k,hk⟩ := ENNReal.exists_inv_two_pow_lt mass
  have h := tableTree_branch.mpr (hk.le.trans (measure_mono sub))
  obtain ⟨q,hq,good⟩ := internalBranch z (resident k) (tableTree_words _ _ _)
    (tableTree_closed _ _ _) h
  refine ⟨q,hq,plot_compact _ _ _,?_⟩
  exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (pow_ne_zero _ (by simp)))
    (tableTree_branch.mp good))

end IU821Internal
