import IUGregoryAnalyticCommitmentSentence

universe u
namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical
noncomputable section

/-- Rename predicate names only, leaving arity, binding and equality
unchanged. This is not finite-variable renaming. -/
def Formula.mapPredicateIndices (l : ℕ→ℕ) : {n : ℕ} → Formula n → Formula n
  | _, .equal i j => .equal i j
  | _, .relation j s => .relation (l j) s
  | _, .neg p => .neg (mapPredicateIndices l p)
  | _, .conjunction ps => .conjunction (fun i=>mapPredicateIndices l (ps i))
  | _, .existsOne p => .existsOne (mapPredicateIndices l p)

theorem Formula.realize_mapPredicateIndices {D : Type u} (R : RelationTape D)
    (l : ℕ→ℕ) {n : ℕ} (p : Formula n) (t : Fin n→D) :
    (p.mapPredicateIndices l).realize R t ↔ p.realize (fun k i s=>R k (l i) s) t := by
  induction p with
  | equal i j => rfl
  | relation j s => rfl
  | neg p ih => exact not_congr (ih t)
  | conjunction ps ih => exact forall_congr' (fun i=>ih i t)
  | existsOne p ih => exact exists_congr (fun x=>ih (Fin.snoc t x))

/-- The Borel sentence and tuple types use all bit names, unlike
analytic commitment expansions, whose odd slots have different roles. -/
def unaryTapeRead {D : Type u} (R : RelationTape D) (x : D) : Cantor :=
  fun i=>decide (R 1 i (fun _=>x))

theorem unaryTapeRead_bitTape {D : Type u} (g : D→Cantor) :
    unaryTapeRead (bitTape g)=g := by
  funext x j
  cases h : g x j <;> simp [unaryTapeRead,bitTape,h]

theorem Formula.realize_bit_unaryTapeRead {D : Type u} (R : RelationTape D)
    {n : ℕ} (s : Fin n→D) (i : Fin n) (b : ℕ) (v : Bool) :
    (Formula.bit i b v).realize R s ↔ unaryTapeRead R (s i) b=v := by
  have e : s∘(fun _ : Fin 1=>i)=(fun _ : Fin 1=>s i) := rfl
  cases v <;> simp [Formula.bit,Formula.realize,unaryTapeRead,e]

/-- Non-unary predicate interpretations need not be empty or even
specified in any uniform way. Only the original unary bits matter. -/
theorem EnumerationTest.forceFormula_exact_unaryTapeRead {D : Type u}
    (R : RelationTape D) (c : EnumerationTest) {n : ℕ} (t : Fin n→D) :
    (c.forceFormula n).realize R t ↔ c.forces (unaryTapeRead R) t := by
  induction c generalizing n with
  | atom i b v =>
    change (∀ k,(if h : i<n+k then
      Formula.allExtra k ((Formula.inj (n+k)).implies (.bit ⟨i,h⟩ b v))
      else .triv n).realize R t) ↔ _
    apply forall_congr'
    intro k
    by_cases h : i<n+k
    · simp only [dite_eq_left h,Formula.realize_allExtra]
      exact allSnoc_congr k _ _ (fun w=>by
        rw [Formula.realize_implies,Formula.realize_inj,Formula.realize_bit_unaryTapeRead]) t
    · simp only [dite_eq_right h,Formula.realize_triv]
  | neg c ih =>
    change (∀ k,(Formula.allExtra k ((Formula.inj (n+k)).implies
      (.neg (c.forceFormula (n+k))))).realize R t) ↔ _
    simp only [EnumerationTest.forces,Formula.realize_allExtra]
    exact forall_congr' (fun k=>allSnoc_congr k _ _ (fun w=>by
      rw [Formula.realize_implies,Formula.realize_inj]
      simp only [Formula.realize,ih]) t)
  | conjunction cs ih => exact forall_congr' (fun i=>ih i t)

def borelHullSentence (c : EnumerationTest) : Formula 0 :=
  infiniteDomainSentence.andTwo
    ((distinctBitsSentence.mapPredicateIndices (fun i=>i/2)).andTwo (c.forceFormula 0))

theorem borelHullSentence_exact {D : Type u} (R : RelationTape D) (c : EnumerationTest) :
    RawSatisfies R (borelHullSentence c) ↔
    Infinite D ∧ Injective (unaryTapeRead R) ∧
      c.forces (unaryTapeRead R) (fun i=>Fin.elim0 i) := by
  rw [borelHullSentence,rawSatisfies_andTwo,rawSatisfies_andTwo,infiniteDomainSentence_exact]
  have e : RawSatisfies R (distinctBitsSentence.mapPredicateIndices (fun i=>i/2)) ↔
      Injective (unaryTapeRead R) := by
    change (distinctBitsSentence.mapPredicateIndices (fun i=>i/2)).realize R
      (fun i=>Fin.elim0 i) ↔ Injective (unaryTapeRead R)
    rw [Formula.realize_mapPredicateIndices]
    change RawSatisfies (fun k i s=>R k (i/2) s) distinctBitsSentence ↔ _
    rw [distinctBitsSentence_exact]
    have h : modelBits (fun k i s=>R k (i/2) s)=unaryTapeRead R := by
      funext x j
      simp [modelBits,unaryTapeRead]
    rw [h]
  rw [e]
  exact and_congr_right (fun _=>and_congr_right fun _=>EnumerationTest.forceFormula_exact_unaryTapeRead R c _)

end
end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.borelHullSentence_exact
