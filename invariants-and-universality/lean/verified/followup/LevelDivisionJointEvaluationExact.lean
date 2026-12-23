module
public import LevelDivisionAlgebraExact
public import LevelDivisionBorelFiniteSumExact

@[expose] public section
universe u v w

namespace InvariantsUniversality.LevelDivision
open scoped Code BigOperators Classical
open Code
noncomputable section

theorem residueMultilinear_raw_formula {X C : Type*} [AddCommGroup C] {k r : ℕ}
    (hk : 0 < k) (f : ResidueMultilinear X r k C) (a : Fin r → Raw X (ZMod k)) :
    f (fun i => pack (a i)) = ∑ p : (∀ i, Fin (a i).1),
      (∏ i, ((a i).2 (p i).val).2.val : ℤ) •
        f (fun i => stageUnit k ((a i).2 (p i).val).1) := by
  let _ : NeZero k := ⟨hk.ne'⟩
  unfold pack
  rw [f.map_sum]
  apply Finset.sum_congr rfl
  intro p _
  have halg (i : Fin r) : Finsupp.single ((a i).2 (p i).val).1 ((a i).2 (p i).val).2 =
      (((a i).2 (p i).val).2.val : ℤ) • stageUnit k ((a i).2 (p i).val).1 := by
    ext z
    by_cases hz : z = ((a i).2 (p i).val).1
    · rw [hz, Finsupp.single_eq_same, Finsupp.smul_apply, stageUnit, Finsupp.single_eq_same,
        zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
    · simp [stageUnit, Finsupp.single_eq_of_ne hz]
  simp_rw [halg]
  exact f.map_smul_univ _ _

@[irreducible] def rawRootEvaluation {X P : Type*} {r k : ℕ} (d : ℕ)
    (f : P → CompletionForm X r)
    (z : P) (a : Fin r → Raw X (ZMod k)) : TorsionValues X :=
  ∑ j : (∀ i, Fin (a i).1),
    (∏ i, ((a i).2 (j i).val).2.val : ℤ) •
      coordinateRoot d (f z (basisTuple (fun i => ((a i).2 (j i).val).1)))

theorem rawRootEvaluation_measurable {X P : Type*} [LinearOrder X] [Inhabited X]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace P]
    (hX : MeasurableSet {p : X × X | p.1 < p.2}) {r k : ℕ} (d : ℕ)
    (f : P → CompletionForm X r)
    (hf : Measurable (fun q : P × (Fin r → FactorialCompletion X) => f q.1 q.2)) :
    Measurable (fun q : P × (Fin r → Raw X (ZMod k)) => rawRootEvaluation d f q.1 q.2) := by
  let A := P × (Fin r → Raw X (ZMod k))
  let len (q : A) (i : Fin r) := (q.2 i).1
  have hl : Measurable len := measurable_pi_iff.mpr (fun i =>
    ((measurable_pi_apply i).comp (measurable_snd : Measurable (Prod.snd : A → _))).fst)
  let b (n : Fin r → ℕ) (q : A) : TorsionValues X :=
    ∑ j : (∀ i, Fin (n i)),
      (∏ i, ((q.2 i).2 (j i).val).2.val : ℤ) •
        coordinateRoot d (f q.1 (basisTuple (fun i => ((q.2 i).2 (j i).val).1)))
  have hb (n : Fin r → ℕ) : Measurable (b n) := by
    apply measurable_coded_sum hX
    intro j _
    have ha (i : Fin r) : Measurable (fun q : A => (q.2 i).2 (j i).val) :=
      (rawEntry_measurable (j i).val).comp
        ((measurable_pi_apply i).comp (measurable_snd : Measurable (Prod.snd : A → _)))
    have hcoe : Measurable (fun q : A => (∏ i, ((q.2 i).2 (j i).val).2.val : ℤ)) :=
      measurable_countable_finset_prod _ _
        (fun i _ => (measurable_of_countable (fun c : ZMod k => (c.val : ℤ))).comp (ha i).snd)
    have hval : Measurable (fun q : A => f q.1 (basisTuple (fun i => ((q.2 i).2 (j i).val).1))) :=
      hf.comp (measurable_fst.prodMk (measurable_pi_iff.mpr (fun i =>
        (completionBasis_measurable hX).comp (ha i).fst)))
    exact (codedFinsupp_zsmul_measurable hX).comp
      (hcoe.prodMk ((coordinateRoot_measurable hX d).comp hval))
  unfold rawRootEvaluation
  change Measurable (fun q => b (len q) q)
  exact measurable_countable_cases len hl b hb

@[irreducible] def frozenRawInput {X : Type*} [LinearOrder X] [Inhabited X] (k : ℕ)
    (x : FactorialCompletion X) : Raw X (ZMod k) :=
  if h : 0 < k then (canonicalCode (reduce X k h x)).val else (0, fun _ => (default, 0))

theorem frozenRawInput_measurable {X : Type*} [LinearOrder X] [Inhabited X]
    [MeasurableSpace X] [StandardBorelSpace X]
    (hX : MeasurableSet {p : X × X | p.1 < p.2}) (k : ℕ) :
    Measurable (frozenRawInput k : FactorialCompletion X → Raw X (ZMod k)) := by
  unfold frozenRawInput
  change Measurable (fun x : FactorialCompletion X =>
    if h : 0 < k then (canonicalCode (reduce X k h x)).val else (0, fun _ => (default, 0)))
  by_cases h : 0 < k
  · simp only [dite_eq_left h]
    exact measurable_subtype_coe.comp (canonicalCode_measurable.comp (reduce_measurable hX k h))
  · simp only [dite_eq_right h]
    exact measurable_const

theorem levelRoot_as_rawEvaluation {X P : Type*} [LinearOrder X] [Inhabited X] {r m d : ℕ}
    (hm : 0 < m) (hd : 0 < d) (f : P → CompletionForm X r) (z : P)
    (hf : IsAtLevel (f z) hm) (x : Fin r → FactorialCompletion X) :
    levelRoot hm hd (f z) hf x =
      rawRootEvaluation d f z (fun i => frozenRawInput (m*d) (x i)) := by
  let a (i : Fin r) := frozenRawInput (m*d) (x i)
  have he (i : Fin r) : pack (a i) = reduce X (m*d) (Nat.mul_pos hm hd) (x i) := by
    simp only [a, frozenRawInput, dite_eq_left (Nat.mul_pos hm hd), pack_canonicalCode]
  change rootStage hd (f z) hf.2 (fun i => reduce X (m*d) (Nat.mul_pos hm hd) (x i)) =
    rawRootEvaluation d f z a
  simp_rw [← he]
  rw [residueMultilinear_raw_formula (Nat.mul_pos hm hd)]
  unfold rawRootEvaluation
  simp_rw [rootStage_basis]

theorem frozenRawTuple_measurable {X P : Type*} [LinearOrder X] [Inhabited X]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace P]
    (hX : MeasurableSet {p : X × X | p.1 < p.2}) (k r : ℕ) :
    Measurable (fun q : P × (Fin r → FactorialCompletion X) =>
      (q.1, fun i : Fin r => frozenRawInput k (q.2 i))) := by
  refine measurable_fst.prodMk (measurable_pi_iff.mpr (fun i => ?_))
  exact (frozenRawInput_measurable hX k).comp ((measurable_pi_apply i).comp measurable_snd)

theorem frozenRootEvaluation_measurable {X P : Type*} [LinearOrder X] [Inhabited X]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace P]
    (hX : MeasurableSet {p : X × X | p.1 < p.2}) {r : ℕ}
    (f : P → CompletionForm X r)
    (heval : Measurable (fun q : P × (Fin r → FactorialCompletion X) => f q.1 q.2))
    (m d : ℕ) :
    Measurable (fun q : P × (Fin r → FactorialCompletion X) =>
      rawRootEvaluation (X := X) (P := P) (r := r) (k := m*d) d f q.1
        (fun i => frozenRawInput (X := X) (m*d) (q.2 i))) := by
  have h : Measurable (fun q : P × (Fin r → Raw X (ZMod (m*d))) =>
      rawRootEvaluation (X := X) (P := P) (r := r) (k := m*d) d f q.1 q.2) :=
    rawRootEvaluation_measurable (k := m*d) hX d f heval
  have hs : Measurable (fun q : P × (Fin r → FactorialCompletion X) =>
      (q.1, fun i : Fin r => frozenRawInput (X := X) (m*d) (q.2 i))) :=
    frozenRawTuple_measurable (X := X) (P := P) hX (m*d) r
  exact h.comp hs

theorem levelRoot_jointly_measurable {X P : Type*} [LinearOrder X] [Inhabited X]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace P]
    (hX : MeasurableSet {p : X × X | p.1 < p.2}) {r : ℕ}
    (f : P → CompletionForm X r)
    (heval : Measurable (fun q : P × (Fin r → FactorialCompletion X) => f q.1 q.2))
    (m d : P → ℕ) (hmm : Measurable m) (hdm : Measurable d)
    (hm : ∀ p, 0 < m p) (hd : ∀ p, 0 < d p) (hf : ∀ p, IsAtLevel (f p) (hm p)) :
    Measurable (fun q : P × (Fin r → FactorialCompletion X) =>
      levelRoot (hm q.1) (hd q.1) (f q.1) (hf q.1) q.2) := by
  let g (b : ℕ × ℕ) (q : P × (Fin r → FactorialCompletion X)) : TorsionValues X :=
    rawRootEvaluation (X := X) (P := P) (r := r) (k := b.1*b.2) b.2 f q.1
      (fun i => frozenRawInput (X := X) (b.1*b.2) (q.2 i))
  have hg (b : ℕ × ℕ) : Measurable (g b) :=
    frozenRootEvaluation_measurable hX f heval b.1 b.2
  have hp : Measurable (fun q : P × (Fin r → FactorialCompletion X) => (m q.1,d q.1)) :=
    (hmm.comp measurable_fst).prodMk (hdm.comp measurable_fst)
  have hr := measurable_countable_cases _ hp g hg
  have he (q : P × (Fin r → FactorialCompletion X)) :
      levelRoot (hm q.1) (hd q.1) (f q.1) (hf q.1) q.2 = g (m q.1,d q.1) q :=
    levelRoot_as_rawEvaluation (hm q.1) (hd q.1) f q.1 (hf q.1) q.2
  exact (funext he).symm ▸ hr

def levelZeroEquiv (X : Type*) : LevelForms X 0 ≃+ TorsionValues X where
  toFun f := f.val (fun i => Fin.elim0 i)
  invFun a := ⟨MultilinearMap.constOfIsEmpty ℤ (fun _ : Fin 0 => FactorialCompletion X) a, by
    obtain ⟨m, hm, ha⟩ := torsionValues_have_order a
    exact ⟨m, hm, ⟨⟨MultilinearMap.constOfIsEmpty ℤ (fun _ : Fin 0 => Residues X m) a, rfl⟩,
      fun _ => ha⟩⟩⟩
  left_inv f := by
    apply Subtype.ext
    apply MultilinearMap.ext
    intro x
    exact congrArg f.val (Subsingleton.elim (fun i => Fin.elim0 i) x)
  right_inv a := by
    rfl
  map_add' _ _ := rfl

theorem cantor_level_division {P : Type*} [MeasurableSpace P] {r : ℕ}
    (f : P → CompletionForm CantorLex r) (m d : P → ℕ)
    (heval : Measurable (fun q : P × (Fin r → FactorialCompletion CantorLex) => f q.1 q.2))
    (hmm : Measurable m) (hdm : Measurable d)
    (hm : ∀ p, 0 < m p) (hd : ∀ p, 0 < d p) (hf : ∀ p, IsAtLevel (f p) (hm p)) :
    ∃ g : P → CompletionForm CantorLex r,
      (∀ p, IsAtLevel (g p) (Nat.mul_pos (hm p) (hd p))) ∧
      (∀ p, d p • g p = f p) ∧
      Measurable (fun q : P × (Fin r → FactorialCompletion CantorLex) => g q.1 q.2) :=
  ⟨fun p => levelRoot (hm p) (hd p) (f p) (hf p),
    fun p => levelRoot_at_level (hm p) (hd p) (f p) (hf p),
    fun p => levelRoot_scalar_eq (hm p) (hd p) (f p) (hf p),
    levelRoot_jointly_measurable cantorLex_measurable_lt f heval m d hmm hdm hm hd hf⟩

end
end InvariantsUniversality.LevelDivision
#print axioms InvariantsUniversality.LevelDivision.cantor_level_division
