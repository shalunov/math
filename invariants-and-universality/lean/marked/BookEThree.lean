module

public import DJKEmbedding
public import BookLookup
public import FiniteApprox

@[expose] public section

open Set Function MeasureTheory

namespace InvariantsUniversality.DJK

open AnchorLookup ChartTable HKLEmbedding

/-- Exact countable product step, with the literal rowwise E₀ comparison
of the earlier cube and finite-table development. -/
theorem countable_product_reduces_EThree {Y : ℕ → Type*} [∀ i, MeasurableSpace (Y i)]
    [∀ i, StandardBorelSpace (Y i)] (F : ∀ i, Setoid (Y i)) (hF : ∀ i, Hyperfinite (F i)) :
    ∃ f : (∀ i, Y i) → CubeTrace.Grid, Measurable f ∧ Injective f ∧
      ∀ x y, (∀ i, F i (x i) (y i)) ↔ CubeTrace.E3 (f x) (f y) := by
  choose r hr hri hR using fun i => exists_borel_embedding_eZero_of_hyperfinite (F i) (hF i)
  let m (x : ∀ i, Y i) (i : ℕ) := r i (x i)
  refine ⟨m,measurable_pi_iff.mpr (fun i => (hr i).comp (measurable_pi_apply i)),?_,?_⟩
  · intro x y h
    exact funext fun n => hri n (congrFun h n)
  · intro x y
    change (∀ i, F i (x i) (y i)) ↔ (∀ i, CubeTrace.E0 (m x i) (m y i))
    exact forall_congr' fun i => (hR i (x i) (y i)).trans TauCeti.eZero_iff_finite

/-- Literal hyperfinite conclusion of Edition VII mr:kz-smooth. Each
finite trace table has the finite exhaustion induced from the genuine
coordinatewise finite exhaustions. The reduction is defined on the whole
source. The statement is an upper bound, not a classification assertion. -/
theorem exists_borel_reduction_to_EThree_of_smooth_fibers
    {P : Type*} [MeasurableSpace P] [StandardBorelSpace P] (E : P → P → Prop)
    (hE : Equivalence E) (hEB : MeasurableSet {v : P × P | E v.1 v.2})
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (F : ∀ i, X i → X i → Prop) (hF : ∀ i, Equivalence (F i))
    (hFB : ∀ i, MeasurableSet {p : X i × X i | F i p.1 p.2})
    (hHyp : ∀ i, Hyperfinite (⟨F i,hF i⟩ : Setoid (X i)))
    (h : P → ∀ i, X i) (hh : Measurable h)
    (hHom : ∀ p q, E p q → ∀ i, F i (h p i) (h q i))
    (hsm : FiberSmooth {v : (∀ i, X i) × P | ∀ i, F i (h v.2 i) (v.1 i)} E) :
    ∃ r : P → CubeTrace.Grid, Measurable r ∧ ∀ p q, E p q ↔ CubeTrace.E3 (r p) (r q) := by
  classical
  choose G hGmono hGB hGfin hGexh using hHyp
  have hcnt (i : ℕ) (x : X i) : {y | F i x y}.Countable := by
    have hEq : {y | F i x y} = ⋃ m, {y | G i m x y} := by
      ext y
      exact (hGexh i x y).trans mem_iUnion.symm
    rw [hEq]
    exact countable_iUnion fun m => (hGfin i m x).countable
  obtain ⟨e,he,hEnum,T,hStd,hT,hEq,_,_,_,hRed⟩ :=
    exists_countable_borel_tables_of_smooth_fibers E hE hEB F hF hFB hcnt h hh hHom hsm
  let Y (n : ℕ) := Table (n := n) e
  let : ∀ n, StandardBorelSpace (Y n) := hStd
  let B (n : ℕ) : Setoid (Y n) := ⟨compare F e,hEq n⟩
  have hTfin (n : ℕ) : Hyperfinite (B n) := by
    let R (m i : ℕ) := (G i m).r
    obtain ⟨hR,hRB,hRfin,hRmono,hRexh⟩ :=
      finite_borel_approximants hF hFB hEnum he R (fun m i => (G i m).iseqv)
        (fun m i => hGB i m) (fun m i => hGfin i m)
        (fun m m' hm i _ _ => Setoid.le_def.mp (hGmono i hm)) (fun i x y hxy => (hGexh i x y).mp hxy) n
    exact ⟨fun m => ⟨approximate F e R m,hR m⟩,
      fun _ _ hm => Setoid.le_def.mpr (fun {a b} => hRmono _ _ hm a b),hRB,hRfin,hRexh⟩
  obtain ⟨r,hr,_,hrR⟩ := countable_product_reduces_EThree B hTfin
  let τ (p : P) (n : ℕ) : Y n := T n p
  exact ⟨r ∘ τ,hr.comp (measurable_pi_iff.mpr hT),fun p q =>
    (hRed p q).trans (hrR (τ p) (τ q))⟩

/-- Literal hyperfinite witness for the book's binary row comparison. -/
theorem cubeTrace_eZero_hyperfinite : Hyperfinite TauCeti.eZero := by
  let S (n : ℕ) : Setoid Cantor :=
    ⟨fun x y => ∀ k ≥ n, x k = y k,⟨fun _ _ _ => rfl,
      fun h k hk => (h k hk).symm,fun h h' k hk => (h k hk).trans (h' k hk)⟩⟩
  refine ⟨S,fun a b h => Setoid.le_def.mpr (fun {x y} hxy k hk => hxy k (h.trans hk)),?_,?_,?_⟩
  · intro n
    rw [show {p : Cantor × Cantor | S n p.1 p.2} =
      ⋂ k ∈ {k : ℕ | n ≤ k}, {p | p.1 k = p.2 k} by ext p; simp; rfl]
    exact MeasurableSet.biInter (Set.to_countable _) fun k _ =>
      measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_fst)
        ((measurable_pi_apply k).comp measurable_snd)
  · intro n x
    let C := {y | S n x y}
    let pref (y : C) (i : Fin n) := y.val i.val
    have hi : Injective pref := by
      intro y z h
      apply Subtype.ext
      funext k
      by_cases hk : k < n
      · exact congrFun h ⟨k,hk⟩
      · have hnk : n ≤ k := Nat.le_of_not_gt hk
        exact (y.property k hnk).symm.trans (z.property k hnk)
    have : Finite C := Finite.of_injective pref hi
    exact C.toFinite
  · intro x y
    rw [TauCeti.eZero_iff,Filter.eventually_atTop]
    rfl

/-- In particular, the exact smooth-fiber statement over the literal E₃
requires no separately supplied finite-approximation data. -/
theorem exists_borel_reduction_over_EThree_of_smooth_fibers
    {P : Type*} [MeasurableSpace P] [StandardBorelSpace P] (E : P → P → Prop)
    (hE : Equivalence E) (hEB : MeasurableSet {v : P × P | E v.1 v.2})
    (h : P → CubeTrace.Grid) (hh : Measurable h)
    (hHom : ∀ p q, E p q → CubeTrace.E3 (h p) (h q))
    (hsm : FiberSmooth {v : CubeTrace.Grid × P | CubeTrace.E3 (h v.2) v.1} E) :
    ∃ r : P → CubeTrace.Grid, Measurable r ∧ ∀ p q, E p q ↔ CubeTrace.E3 (r p) (r q) := by
  let C : Setoid Cantor := TauCeti.eZero
  let F : ∀ _ : ℕ, Cantor → Cantor → Prop := fun _ => C.r
  have hB (n : ℕ) : MeasurableSet {p : Cantor × Cantor | F n p.1 p.2} := by
    obtain ⟨S,_,hB,_,hR⟩ := cubeTrace_eZero_hyperfinite
    have he : {p : Cantor × Cantor | F n p.1 p.2} = ⋃ m, {p | S m p.1 p.2} := by
      ext p
      simpa only [mem_iUnion,mem_ofPred_eq] using hR p.1 p.2
    rw [he]
    exact MeasurableSet.iUnion hB
  have hId (x y : Cantor) : C x y ↔ CubeTrace.E0 x y := TauCeti.eZero_iff_finite
  have hEq : {v : CubeTrace.Grid × P | ∀ i, F i (h v.2 i) (v.1 i)} =
      {v : CubeTrace.Grid × P | CubeTrace.E3 (h v.2) v.1} := by
    ext v
    exact forall_congr' fun i => hId (h v.2 i) (v.1 i)
  have hsm' : FiberSmooth {v : CubeTrace.Grid × P | ∀ i, F i (h v.2 i) (v.1 i)} E :=
    hEq.symm ▸ hsm
  exact exists_borel_reduction_to_EThree_of_smooth_fibers E hE hEB F (fun _ => C.iseqv) hB
    (fun _ => cubeTrace_eZero_hyperfinite) h hh
    (fun p q hp i => (hId (h p i) (h q i)).mpr (hHom p q hp i)) hsm'

end InvariantsUniversality.DJK
end
