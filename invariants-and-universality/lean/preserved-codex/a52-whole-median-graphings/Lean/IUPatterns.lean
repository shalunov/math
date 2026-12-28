import IUGraphing

/-!
Generalization of preserved-codex/a11/src/IUGHLocal.lean. The binary
pattern lemma and chain lift are retained. A finite tuple of binary
tests now realizes every finite alphabet, with no component roots.
-/
namespace IUMedian.Tests
open GH Set TopologicalSpace
open scoped Classical

theorem patterns (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] :
    ∃ C : ℕ → X → Bool, (∀ n, Measurable (C n)) ∧
      ∀ (K : Set X), K.Finite → ∀ c : X → Bool, ∃ n, ∀ x ∈ K, C n x = c x := by
  let := upgradeStandardBorel X
  obtain ⟨b,hb,_,basis⟩ := exists_countable_basis X
  have : Countable ↥b := hb
  obtain ⟨f,hf⟩ := exists_surjective_nat (Finset ↥b)
  let U (n : ℕ) : Set X := ⋃ i ∈ ((f n : Finset ↥b) : Set ↥b), i.val
  have mo (n : ℕ) : MeasurableSet (U n) :=
    MeasurableSet.biUnion (f n).countable_toSet fun i _ => (basis.isOpen i.property).measurableSet
  refine ⟨fun n x => if x ∈ U n then true else false,
    fun n => Measurable.ite (mo n) measurable_const measurable_const,?_⟩
  intro K hK c
  let T := {x ∈ K | c x = true}
  have get (x : T) : ∃ i : ↥b, x.val ∈ i.val ∧ i.val ⊆ (K \ T)ᶜ := by
    have hm : x.val ∈ (K \ T)ᶜ := fun h => h.2 x.property
    obtain ⟨s,hs,hx,sub⟩ := basis.exists_subset_of_mem_open hm (hK.sdiff.isClosed.isOpen_compl)
    exact ⟨⟨s,hs⟩,hx,sub⟩
  choose i hmem hsub using get
  have : Finite T := finite_coe_iff.mpr (hK.subset (sep_subset _ _))
  obtain ⟨F,hF⟩ := (Set.finite_range i).exists_finset_coe
  obtain ⟨n,rfl⟩ := hf F
  refine ⟨n,?_⟩
  intro x hx
  have e : x ∈ U n ↔ c x = true := by
    unfold U
    rw [hF]
    constructor
    · intro h
      obtain ⟨_,⟨y,rfl⟩,he⟩ := mem_iUnion₂.mp h
      have : x ∈ T := by_contra fun ht => hsub y he ⟨hx,ht⟩
      exact this.2
    · intro hc
      let y : T := ⟨x,hx,hc⟩
      exact mem_iUnion₂.mpr ⟨i y,mem_range_self y,hmem y⟩
  simp [e]

theorem richPatterns (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] (D : ℕ) :
    ∃ C : ℕ → X → Fin (D+1), (∀ n, Measurable (C n)) ∧
      ∀ (K : Set X), K.Finite → ∀ c : X → Fin (D+1), ∃ n, ∀ x ∈ K, C n x = c x := by
  obtain ⟨B,hm,hr⟩ := patterns X
  let enc (i j : Fin (D+1)) := decide (i = j)
  have hi : Function.Injective enc := by
    intro i j e
    have t := congrFun e i
    simpa [enc,eq_comm] using t
  let dec := Function.invFun enc
  have inv : Function.LeftInverse dec enc := Function.leftInverse_invFun hi
  obtain ⟨f,hf⟩ := exists_surjective_nat (Fin (D+1) → ℕ)
  let C (n : ℕ) (x : X) := dec (fun j => B (f n j) x)
  refine ⟨C,?_,?_⟩
  · intro n
    exact (measurable_of_countable dec).comp (Measurable.of_eval (f:=fun x j => B (f n j) x) fun j => hm (f n j))
  intro K hK c
  choose g hg using fun i => hr K hK (fun x => enc (c x) i)
  obtain ⟨n,hn⟩ := hf g
  refine ⟨n,fun x hx => ?_⟩
  unfold C
  rw [hn,show (fun j => B (g j) x) = enc (c x) from funext (fun j => hg j x hx)]
  exact inv _

variable {X : Type*} {G : SimpleGraph X} {S D T : Set X} {x y v : X} {r : ℕ}

private theorem lift (h : F G r D x y) (sub : D ⊆ S)
    (e : F G r S v x) (p : ∀ z ∈ D, F G r S v z → z ∈ T) : F G r T x y := by
  induction h with
  | start hx => exact .start (p x hx e)
  | step h d hz ih => exact .step ih d (p _ hz ((e.trans (h.mono sub le_rfl)).step d (sub hz)))

variable [MeasurableSpace X] [StandardBorelSpace X] [G.LocallyFinite]

/-- A common ordinary diameter bound transfers to a Borel coloring on
a set whose components at this same scale are all finite. -/
theorem transfer {D : ℕ} (adj : MeasurableSet {p : X × X | G.Adj p.1 p.2}) (ms : MeasurableSet S)
    (fin : ∀ x, {y | F G r S x y}.Finite)
    {b : ℕ} (c : X → Fin (D+1)) (hb : ∀ i, Bound G r {x | c x = i} b) :
    ∃ g : X → Fin (D+1), Measurable g ∧ ∀ i, Bound G r {x ∈ S | g x = i} b := by
  obtain ⟨C,mC,rich⟩ := richPatterns X D
  let D (n : ℕ) (i : Fin (D+1)) := {x ∈ S | C n x = i}
  have sub (n i) : D n i ⊆ S := sep_subset _ _
  let bad (n : ℕ) (x : X) := ∃ i y, F G r (D n i) x y ∧ ¬ Near G b x y
  have mb (n) : MeasurableSet {x | bad n x} := by
    unfold bad
    rw [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun i => finite_proj
      (fun x y => F G r (D n i) x y ∧ ¬ Near G b x y) ?_
      (fun x => (fin x).subset fun _ h => h.1.mono (sub n i) le_rfl)
    exact (LF.measF adj r (ms.inter (measurableSet_eq_fun (mC n) measurable_const))).inter
      (meas_near (LF.quantLF adj) adj b).compl
  let good (x : X) (n : ℕ) := ¬∃ y, F G r S x y ∧ bad n y
  have mg (n) : MeasurableSet {x | good x n} :=
    (finite_proj (fun x y => F G r S x y ∧ bad n y)
      ((LF.measF adj r ms).inter ((mb n).preimage measurable_snd))
      (fun x => (fin x).subset fun _ h => h.1)).compl
  have ex (x : X) : ∃ n, good x n := by
    obtain ⟨n,hn⟩ := rich _ (fin x) c
    refine ⟨n,?_⟩
    rintro ⟨y,hy,i,z,f,hz⟩
    exact hz (hb i (lift f (sub n i) hy fun w hw h => (hn w h).symm.trans hw.2))
  let pick x := Nat.find (ex x)
  have same {x y : X} (e : F G r S x y) (n : ℕ) (h : good x n) : good y n :=
    fun ⟨z,f,k⟩ => h ⟨z,e.trans f,k⟩
  have eq {x y : X} (e : F G r S x y) : pick x = pick y :=
    le_antisymm (Nat.find_min' (ex x) (same e.symm _ (Nat.find_spec (ex y))))
      (Nat.find_min' (ex y) (same e _ (Nat.find_spec (ex x))))
  let g (x : X) := C (pick x) x
  have hm : Measurable (fun p : X × ℕ => C p.2 p.1) := measurable_from_prod_countable_left mC
  refine ⟨g,hm.comp (measurable_id.prodMk (measurable_find ex mg)),?_⟩
  intro i x y h
  have hx : F G r S x x := .start h.left.1
  by_contra hn
  refine Nat.find_spec (ex x) ⟨x,hx,i,y,?_,hn⟩
  apply lift h (sep_subset _ _) hx
  intro w hw e
  exact ⟨hw.1,show C (pick x) w = i from (congrArg (fun j => C j w) (eq e)).trans hw.2⟩

end IUMedian.Tests

