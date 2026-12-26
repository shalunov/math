import HeadSelection

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}
open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar exists_prefix)

/-- The finite rectangular patterns used to interpret a measure code. -/
def rows (e : Numbering A) (k : ℕ) :=
  (Finset.range k).preimage e.num e.inj.injOn

theorem mem_rows (e : Numbering A) (k : ℕ) (i : I) :
    i ∈ rows e k ↔ e.num i < k := by
  rw [rows,Finset.mem_preimage,Finset.mem_range]

abbrev Pattern (e : Numbering A) (k : ℕ) := ↥(rows e k) → Fin k → Bool

def observe (e : Numbering A) (k : ℕ) (r : I → Tape) : Pattern e k :=
  fun i j => r i.val j.val

def accepted (e : Numbering A) (w : Cover M) (n k : ℕ) :=
  Finset.univ.filter fun b : Pattern e k =>
    ∃ s : Samples A, Hits e w n k (arr s) ∧ observe e k (arr s) = b

def atom (e : Numbering A) (k : ℕ) (b : Pattern e k) :=
  {x | observe e k x = b}

theorem atom_mass (e : Numbering A) (k : ℕ) (b : Pattern e k) :
    MeasurableSet (atom e k b) ∧
    Measure.infinitePi (fun _ : I => fairHaar) (atom e k b) =
      (((2 : ℝ≥0∞)^k)⁻¹)^(rows e k).card := by
  let a := fun i : I => if h : i ∈ rows e k then b ⟨i,h⟩ else fun _ => false
  let t := fun i : I => {r : Tape | ∀ j : Fin k, r j.val = a i j}
  have mt (i) : MeasurableSet (t i) := by
    have eq : t i = ⋂ j : Fin k, (fun x : Tape => x j.val) ⁻¹' {a i j} := by
      ext x
      simp [t]
    rw [eq]
    exact MeasurableSet.iInter fun j : Fin k =>
      (continuous_apply j.val : Continuous (fun x : Tape => x j.val)).measurable
        (measurableSet_singleton _)
  have eq : atom e k b = Set.pi (rows e k : Set I) t := by
    ext r
    constructor
    · intro h i hi j
      change observe e k r = b at h
      simpa only [observe,a,dite_eq_left (show i ∈ rows e k from hi)] using
        (congrFun (congrFun h ⟨i,hi⟩) j)
    · intro h
      apply funext
      intro i
      apply funext
      intro j
      simpa only [observe,a,dite_eq_left i.property] using h i.val i.property j
  rw [eq]
  refine ⟨MeasurableSet.pi (rows e k).countable_toSet (fun i _ => mt i),?_⟩
  rw [Measure.infinitePi_pi _ (fun i _ => mt i)]
  simp only [t,ClassHitTests.originalFairPrefix844,Finset.prod_const]

theorem mass_hits (e : Numbering A) (w : Cover M) (n k : ℕ) :
    Measure.infinitePi (fun _ : I => fairHaar) {r | Hits e w n k r} =
      (accepted e w n k).card • (((2 : ℝ≥0∞)^k)⁻¹)^(rows e k).card := by
  have eq : {r | Hits e w n k r} =
      ⋃ b ∈ accepted e w n k, atom e k b := by
    ext r
    simp only [Set.mem_iUnion,accepted,Finset.mem_filter,Finset.mem_univ,true_and,
      atom,Set.mem_ofPred]
    constructor
    · intro h
      obtain ⟨d,hd⟩ := approxCentre e r k
      refine ⟨observe e k r,⟨centre e d,fromPoint h hd,?_⟩,rfl⟩
      exact funext fun i => funext fun j =>
        (hd i.val ((mem_rows e k i.val).mp i.property) _ j.isLt).symm
    · rintro ⟨b,⟨s,hs,hb⟩,hr⟩
      obtain ⟨l,p,hl,hp,hsp⟩ := hs
      refine ⟨l,p,hl,hp,through hl hsp ?_⟩
      intro i hi j hj
      exact congrFun (congrFun (hr.trans hb.symm) ⟨i,(mem_rows e k i).mpr hi⟩) ⟨j,hj⟩
  rw [eq,measure_biUnion_finset _ (fun b _ => (atom_mass e k b).1)]
  · simp only [(atom_mass e k _).2,Finset.sum_const]
  · intro b _ c _ h
    exact Set.disjoint_left.mpr fun _ hb hc => h (Eq.trans (Eq.symm hb) hc)

/-- A model-code test using only finite patterns and dyadic masses. -/
theorem fair_test (e : Numbering A) (w : Cover M) :
    Valid e .fair w ↔ ∀ n k : ℕ,
      (accepted e w n k).card • (((2 : ℝ≥0∞)^k)⁻¹)^(rows e k).card ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
  have mono (n : ℕ) : Monotone (fun k => {x | Hits e w n k x}) := by
    intro k l h x hx
    obtain ⟨d,s,hd,ht⟩ := hx
    exact ⟨d,s,hd.trans h,ht⟩
  have eq (n : ℕ) : opens e w n = ⋃ k : ℕ, {x | Hits e w n k x} := by
    ext x
    constructor
    · rintro ⟨l,s,hs,hx⟩
      exact Set.mem_iUnion.mpr ⟨l,l,s,le_rfl,hs,hx⟩
    · intro hx
      obtain ⟨k,l,s,_,hs,hr⟩ := Set.mem_iUnion.mp hx
      exact ⟨l,s,hs,hr⟩
  unfold Valid
  simp only [eq,(mono _).measure_iUnion,mass_hits,iSup_le_iff]

theorem cylinder_basis (e : Numbering A) {O : Set (I → Tape)}
    (ho : IsOpen O) (hne : O.Nonempty) :
    ∃ k, ∃ s : Samples A, cylinder e k s ⊆ O := by
  obtain ⟨r,hr⟩ := hne
  obtain ⟨F,u,hu,hs⟩ := isOpen_pi_iff.mp ho r hr
  choose n en hn using fun i : ↥F =>
    exists_prefix (hu i.val i.property).1 (hu i.val i.property).2 (e.num i.val+1)
  obtain ⟨k,hk⟩ := (Set.finite_range n).bddAbove
  obtain ⟨d,hd⟩ := approxCentre e r k
  refine ⟨k,centre e d,fun x hx => hs ?_⟩
  intro i hi
  have hi' := hk (Set.mem_range_self (f:=n) (⟨i,hi⟩ : ↥F))
  have hi'' : e.num i < k := lt_of_lt_of_le (en ⟨i,hi⟩) hi'
  apply hn ⟨i,hi⟩
  apply PiNat.mem_cylinder_iff.mpr
  intro j hj
  have hj' := lt_of_lt_of_le hj hi'
  exact (hx i hi'' _ hj').trans (hd i hi'' _ hj').symm

theorem category_test (e : Numbering A) (w : Cover M) :
    Valid e .category w ↔ ∀ (n k : ℕ) (s : Samples A), ∃ t : Samples A,
      arr t ∈ cylinder e k s ∧ arr t ∈ opens e w n := by
  constructor
  · intro h n k s
    obtain ⟨x,hx,l,b,hb,xb⟩ := (h n).inter_open_nonempty _
      (open_cylinder e k s) ⟨arr s,fun _ _ _ _ => rfl⟩
    obtain ⟨d,hd⟩ := approxCentre e x (max k l)
    exact ⟨centre e d,
      fun i hi j hj => (hd _ (lt_max_of_lt_left hi) _ (lt_max_of_lt_left hj)).symm.trans (hx i hi j hj),
      l,b,hb,fun i hi j hj =>
        (hd _ (lt_max_of_lt_right hi) _ (lt_max_of_lt_right hj)).symm.trans (xb i hi j hj)⟩
  · intro h n
    apply dense_iff_inter_open.mpr
    intro O ho ne
    obtain ⟨k,s,hs⟩ := cylinder_basis e ho ne
    obtain ⟨t,ht,hw⟩ := h n k s
    exact ⟨arr t,hs ht,hw⟩

end InternalRHead
