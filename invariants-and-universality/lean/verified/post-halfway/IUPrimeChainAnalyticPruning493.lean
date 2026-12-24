import IUPrimeExtensionStructureStability

open Set Function Filter MeasureTheory Ordinal Order Topology
open scoped Classical Topology
namespace InvariantsUniversality.PrimeChain
open PrimeExtension

abbrev BaireTape := ℕ→ℕ

def naturalPath (z : BaireTape) : ℕ→List ℕ
  | 0 => []
  | n+1 => z n :: naturalPath z n

@[simp] theorem naturalPath_length (z : BaireTape) (n : ℕ) : (naturalPath z n).length=n := by
  induction n <;> simp [naturalPath, *]

theorem naturalPath_eq_prefix {z w : BaireTape} {n : ℕ} (h : naturalPath z n=naturalPath w n) :
    ∀ i<n,z i=w i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have h' := List.cons.inj h
    intro i hi
    by_cases e : i=n
    · exact e.symm ▸ h'.1
    · exact ih h'.2 i (by omega)

def closedWitnessNode (f : BaireTape→Cantor) (u : List ℕ) : Set Cantor :=
  {c | ∃ s : BaireTape,naturalPath s u.length=u ∧ f s ∈ PiNat.cylinder c u.length}

theorem closedWitnessNode_cylinder_constant (f : BaireTape→Cantor) (u : List ℕ)
    {c d : Cantor} (h : d∈PiNat.cylinder c u.length) :
    d∈closedWitnessNode f u ↔ c∈closedWitnessNode f u := by
  have e := PiNat.mem_cylinder_iff_eq.mp h
  exact exists_congr (fun _=>and_congr_right (fun _=>by rw [e]))

theorem closedWitnessNode_open (f : BaireTape→Cantor) (u : List ℕ) :
    IsOpen (closedWitnessNode f u) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro c hc
  exact ⟨PiNat.cylinder c u.length,fun d hd=>(closedWitnessNode_cylinder_constant f u hd).mpr hc,
    PiNat.isOpen_cylinder (fun _ : ℕ=>Bool) _ _,PiNat.self_mem_cylinder _ _⟩

theorem closedWitnessNode_closed (f : BaireTape→Cantor) (u : List ℕ) :
    IsClosed (closedWitnessNode f u) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  intro c hc
  exact ⟨PiNat.cylinder c u.length,fun d hd hn=>hc ((closedWitnessNode_cylinder_constant f u hd).mp hn),
    PiNat.isOpen_cylinder (fun _ : ℕ=>Bool) _ _,PiNat.self_mem_cylinder _ _⟩

theorem closedWitnessNode_real_branch {f : BaireTape→Cantor} (hf : Continuous f) (c : Cantor) :
    c∈range f ↔ ∃ q : BaireTape,∀ n,c∈closedWitnessNode f (naturalPath q n) := by
  constructor
  · rintro ⟨q,rfl⟩
    refine ⟨q,fun n=>⟨q,?_,PiNat.self_mem_cylinder _ _⟩⟩
    simp
  · rintro ⟨q,hq⟩
    refine ⟨q,?_⟩
    funext k
    let O : Set BaireTape := {z | f z k=f q k}
    have ho : IsOpen O := (isOpen_discrete ({f q k} : Set Bool)).preimage
      ((continuous_apply k).comp hf)
    have hqO : q∈O := rfl
    obtain ⟨_,⟨z,n,rfl⟩,hz,inc⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ=>ℕ)).exists_subset_of_mem_open hqO ho
    let m := max n (k+1)
    obtain ⟨s,hs,hs'⟩ := hq m
    have eq : naturalPath s m=naturalPath q m := by simpa only [naturalPath_length] using hs
    have sq : s∈PiNat.cylinder q m := naturalPath_eq_prefix eq
    have sq' : s∈PiNat.cylinder q n := PiNat.cylinder_anti _ (le_max_left _ _) sq
    have sz : s∈PiNat.cylinder z n := (PiNat.mem_cylinder_iff_eq.mp hz) ▸ sq'
    have fs : f s k=f q k := inc sz
    have fsc : f s k=c k :=
      hs' k (by rw [naturalPath_length]; exact (Nat.lt_succ_self k).trans_le (le_max_right _ _))
    exact fs.symm.trans fsc

/-- Actual raw Baire witness tree for a fixed analytic Cantor set. -/
structure AnalyticWitnessTree (A : Set Cantor) where
  node : List ℕ → Set Cantor
  closed_node : ∀ u,IsClosed (node u)
  open_node : ∀ u,IsOpen (node u)
  actual : ∀ c,c∈A ↔ ∃ q : BaireTape,∀ n,c∈node (naturalPath q n)

theorem analyticWitnessTree {A : Set Cantor} (h : AnalyticSet A) :
    Nonempty (AnalyticWitnessTree A) := by
  rw [AnalyticSet] at h
  rcases h with rfl|⟨f,hf,rfl⟩
  · refine ⟨⟨fun _=>∅,fun _=>isClosed_empty,fun _=>isOpen_empty,fun c=>?_⟩⟩
    exact iff_of_false (notMem_empty c) (fun ⟨_,h⟩=>h 0)
  · exact ⟨⟨closedWitnessNode f,closedWitnessNode_closed f,
      closedWitnessNode_open f,closedWitnessNode_real_branch hf⟩⟩

def leafSurvives (a : Ordinal.{0}) (S : Set (List ℕ)) (u : List ℕ) : Prop :=
  u∈S ∧ ∀ b : Ordinal.{0},b<a → ∃ k : ℕ,leafSurvives b S (k::u)
termination_by a
decreasing_by assumption

theorem leafSurvives.mono_rank {a b : Ordinal.{0}} {S : Set (List ℕ)} {u : List ℕ}
    (h : leafSurvives b S u) (le : a≤b) : leafSurvives a S u := by
  rw [leafSurvives] at h ⊢
  exact ⟨h.1,fun t ht=>h.2 t (ht.trans_le le)⟩

theorem leafSurvives.mem {a : Ordinal.{0}} {S : Set (List ℕ)} {u : List ℕ}
    (h : leafSurvives a S u) : u∈S := by
  rw [leafSurvives] at h
  exact h.1

theorem branch_survives_all {S : Set (List ℕ)} {q : BaireTape}
    (hQ : ∀ n,naturalPath q n∈S) (a : Ordinal.{0}) (n : ℕ) :
    leafSurvives a S (naturalPath q n) := by
  revert n
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro n
    rw [leafSurvives]
    exact ⟨hQ n,fun b hb=>⟨q n,ih b hb (n+1)⟩⟩

theorem some_countable_pruning_distinguishes {S : Set (List ℕ)} :
    ¬ (∃ q : BaireTape,∀ n,naturalPath q n∈S) ↔
    ∃ a : CountableRank,¬ leafSurvives a.val S [] := by
  constructor
  · intro hn
    let v (u : List ℕ) (a : CountableRank) : ℝ :=
      if leafSurvives a.val S u then 1 else 0
    have ant (u : List ℕ) : Antitone (v u) := by
      intro a b hab
      by_cases h : leafSurvives b.val S u
      · simp only [v,ite_eq_left h,ite_eq_left (h.mono_rank hab),le_refl]
      · by_cases ha : leafSurvives a.val S u
        · simp only [v,ite_eq_right h,ite_eq_left ha,zero_le_one]
        · simp only [v,ite_eq_right h,ite_eq_right ha,le_refl]
    obtain ⟨a,ha⟩ := real_bank_has_countable_stable_step v ant
    refine ⟨a,?_⟩
    intro h0
    have hchild (u : List ℕ) (hu : leafSurvives a.val S u) :
        ∃ k,leafSurvives a.val S (k::u) := by
      have h : leafSurvives (Order.succ a.val) S u := by
        by_contra h
        have eq := ha u
        change (if leafSurvives a.val S u then (1:ℝ) else 0) =
          (if leafSurvives (Order.succ a.val) S u then (1:ℝ) else 0) at eq
        have h' : ¬ leafSurvives (a.val + 1) S u := by
          simpa only [succ_eq_add_one] using h
        simp [hu, h'] at eq
      rw [leafSurvives] at h
      exact h.2 a.val (Order.lt_succ a.val)
    let T := {u : List ℕ // leafSurvives a.val S u}
    let s : ℕ→T := Nat.rec ⟨[],h0⟩ (fun _ u=>
      ⟨(hchild u.val u.property).choose::u.val,(hchild u.val u.property).choose_spec⟩)
    let q : BaireTape := fun n=>(hchild (s n).val (s n).property).choose
    have same (n : ℕ) : naturalPath q n=(s n).val := by
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (List.cons (q n)) ih
    exact hn ⟨q,fun n=>by rw [same]; exact (s n).property.mem⟩
  · rintro ⟨a,ha⟩ ⟨q,hq⟩
    exact ha (branch_survives_all hq a.val 0)

namespace AnalyticWitnessTree
variable {A : Set Cantor} (T : AnalyticWitnessTree A)

def survived (a : CountableRank) (u : List ℕ) :
    Set Cantor := {x | leafSurvives a.val {v | x∈T.node v} u}

theorem survived_borel (a : CountableRank) (u : List ℕ) : MeasurableSet (T.survived a u) := by
  obtain ⟨a,ha⟩ := a
  revert u
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro u
    let : Countable (Iio a) := (Cardinal.countable_Iio_of_lt_omega_one ha).to_subtype
    have mb (b : Iio a) (n : ℕ) : MeasurableSet
        (T.survived ⟨b.val,(show b.val<a from b.property).trans (show a<(ω₁:Ordinal.{0}) from ha)⟩ (n::u)) :=
      ih b.val b.property ((show b.val<a from b.property).trans (show a<(ω₁:Ordinal.{0}) from ha)) _
    have e : T.survived ⟨a,ha⟩ u = T.node u ∩
      ⋂ b : Iio a, ⋃ n : ℕ,
        T.survived ⟨b.val,(show b.val<a from b.property).trans (show a<(ω₁:Ordinal.{0}) from ha)⟩ (n::u) := by
      ext x
      change leafSurvives a {v|x∈T.node v} u ↔ _
      rw [leafSurvives]
      simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_iUnion,survived]
      exact and_congr_right (fun _=> ⟨fun h b=>h b.val b.property,fun h b hb=>h ⟨b,hb⟩⟩)
    rw [e]
    exact (T.closed_node u).measurableSet.inter (MeasurableSet.iInter (fun b=>MeasurableSet.iUnion (mb b)))

def pruned (a : CountableRank) : Set Cantor := (T.survived a [])ᶜ

theorem pruned_borel (a : CountableRank) : MeasurableSet (T.pruned a) :=
  (T.survived_borel a []).compl

theorem pruned_mono : Monotone T.pruned :=
  fun _ _ h _ hx hy=>hx (hy.mono_rank h)

theorem complement_exhausted : Aᶜ = ⋃ a : CountableRank,T.pruned a := by
  ext x
  rw [mem_iUnion]
  change x∉A ↔ ∃ a : CountableRank, ¬leafSurvives a.val {v | x∈T.node v} []
  exact (not_congr (T.actual x)).trans
    (some_countable_pruning_distinguishes (S:={v | x∈T.node v}))

end AnalyticWitnessTree
end InvariantsUniversality.PrimeChain
