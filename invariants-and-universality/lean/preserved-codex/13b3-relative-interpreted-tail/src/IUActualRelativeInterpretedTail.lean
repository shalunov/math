import IUActualRelativeInterpretedCut

/-!
# The interpreted tail of the original packed sequence

Keep the point indices, the underlying ordinal sets and the original
witnessing cuts. Only the membership proofs of the points change.
-/

noncomputable section
namespace IU.CardinalFoundation.Relative.Internal.World
open FirstOrder FirstOrder.Language Mark IndiscernibleTerms
universe u

variable (W : World.{u}) {d γ : Ordinal.{u}} {A : ZFSet.{u}}

/-- The value of the embedding is unchanged. Its membership in the
decoded level follows from the same ordinal bound in both hierarchies. -/
def retypePoints (A : ZFSet.{u}) (p : Index.{u} ↪ ↥W.X)
    (ord : ∀ c, (p c).val.IsOrdinal) : Index.{u} ↪ ↥(W.level A W.κ.ord) where
  toFun c := ⟨(p c).val, by
    have hx := (p c).property
    rw [← (ord c).toZFSet_rank_eq] at hx ⊢
    exact (W.H.toZFSet_mem_iff A).mpr ((W.H.toZFSet_mem_iff W.A).mp hx)⟩
  inj' := by
    intro c e he
    exact p.injective (Subtype.ext (congrArg (fun x : W.level A W.κ.ord => x.val) he))

theorem retypePoints_val (A : ZFSet.{u}) (p : Index.{u} ↪ ↥W.X)
    (ord : ∀ c, (p c).val.IsOrdinal) (c : Index.{u}) :
    (W.retypePoints A p ord c).val = (p c).val := rfl

theorem retypePoints_increasing (A : ZFSet.{u}) (p : Index.{u} ↪ ↥W.X)
    (ord : ∀ c, (p c).val.IsOrdinal)
    (inc : ∀ i j, i < j → (p i).val ∈ (p j).val) :
    ∀ i j, i < j → (W.retypePoints A p ord i).val ∈ (W.retypePoints A p ord j).val :=
  inc

/-- Fixed values stay equal below the identical cutoff. A moving slot
continues to refer to exactly the same position of the two tuples. -/
theorem lift_tail_slots (p : Index.{u} ↪ ↥W.X) (ord : ∀ c, (p c).val.IsOrdinal)
    (sub : W.level A W.κ.ord ⊆ W.X)
    (c : Index.{u}) {n m : ℕ} (f g : Fin n → Index.{u})
    (v w : Fin m → ↥(W.level A W.κ.ord))
    (slots : ∀ j, (v j = w j ∧ (v j).val ∈ (W.retypePoints A p ord c).val) ∨
      ∃ i, v j = W.retypePoints A p ord (f i) ∧ w j = W.retypePoints A p ord (g i)) :
    ∀ j, ((inclusion sub ∘ v) j = (inclusion sub ∘ w) j ∧
      ((inclusion sub ∘ v) j).val ∈ (p c).val) ∨
      ∃ i, (inclusion sub ∘ v) j = p (f i) ∧ (inclusion sub ∘ w) j = p (g i) := by
  intro j
  rcases slots j with ⟨eq, below⟩ | ⟨i, left, right⟩
  · exact Or.inl ⟨congrArg (inclusion sub) eq, below⟩
  · exact Or.inr ⟨i, congrArg (inclusion sub) left, congrArg (inclusion sub) right⟩

/-- Apply the original tail law at arity m, without adjoining a name for
the predicate, its marker, or any class of the decoded structure. -/
theorem interpretedTail (E : d.ToType → d.ToType → Prop) (r : d.ToType)
    (hA : A ⊆ γ.toZFSet) (hB : W.A = TwoTracks.pack E r γ A)
    (p : Index.{u} ↪ ↥W.X) (ord : ∀ c, (p c).val.IsOrdinal)
    (tail : TailType W.A p) :
    TailType A (W.retypePoints A p ord) := by
  have memA : A ∈ W.X := (W.twoTracks_outputs_mem E r hA hB).2.2.2.2.2.2
  have sub : W.level A W.κ.ord ⊆ W.X := W.classFor_subset ⟨A, memA⟩
  intro c n f g hf hg cf cg m φ v w slots
  have same := tail c f g hf hg cf cg (Interpretation.translate.{u} φ)
    (inclusion sub ∘ v) (inclusion sub ∘ w) (W.lift_tail_slots p ord sub c f g v w slots)
  have read := Interpretation.realize_translate sub (W.decodedClassFor_iff E r hA hB)
    (W.decodedPredicateFor_iff E r hA hB) φ
  exact (read v).symm.trans (same.trans (read w))

/-- For this particular original cut, the width and marker are below i.
Intersecting the recovered predicate with i therefore leaves it intact. -/
theorem interpretedPointCut (E : d.ToType → d.ToType → Prop) (r : d.ToType)
    (hA : A ⊆ γ.toZFSet) (hB : W.A = TwoTracks.pack E r γ A)
    {i : Ordinal.{u}} (hi : i < W.κ.ord)
    (e : Elementary (W.A ∩ i.toZFSet) (W.level (W.A ∩ i.toZFSet) i) W.A W.X) :
    d < i ∧ γ < i ∧ A ∩ i.toZFSet = A ∧
      Elementary A (W.level A i) A (W.level A W.κ.ord) ∧
      Elementary (A ∩ i.toZFSet) (W.level (A ∩ i.toZFSet) i) A (W.level A W.κ.ord) := by
  obtain ⟨_, hd, hg, _⟩ := W.decodedClassFor_cut hi e E r hA hB
  have eq : A ∩ i.toZFSet = A :=
    ZFSet.inter_eq_left_of_subset fun _ hx => Ordinal.toZFSet_monotone hg.le (hA hx)
  have elem := W.interpretedCut hi e E r hA hB
  exact ⟨hd, hg, eq, elem, by rwa [eq]⟩

/-- Reusable receiver for the exact three clauses witnessed by p in Good.
Each displayed i simultaneously witnesses the original and decoded cuts. -/
theorem interpretedSequence (E : d.ToType → d.ToType → Prop) (r : d.ToType)
    (hA : A ⊆ γ.toZFSet) (hB : W.A = TwoTracks.pack E r γ A)
    (p : Index.{u} ↪ ↥W.X)
    (inc : ∀ i j, i < j → (p i).val ∈ (p j).val)
    (tail : TailType W.A p)
    (cuts : ∀ c, ∃ i < W.κ.ord, (p c).val = i.toZFSet ∧
      Elementary (W.A ∩ i.toZFSet) (W.level (W.A ∩ i.toZFSet) i) W.A W.X) :
    ∃ q : Index.{u} ↪ ↥(W.level A W.κ.ord),
      (∀ c, (q c).val = (p c).val) ∧ EarlyPoints W.level A γ W.κ.ord q ∧
      ∀ c, ∃ i < W.κ.ord, (p c).val = i.toZFSet ∧ (q c).val = i.toZFSet ∧
        d < i ∧ γ < i ∧ A ∩ i.toZFSet = A ∧
        Elementary (W.A ∩ i.toZFSet) (W.level (W.A ∩ i.toZFSet) i) W.A W.X ∧
        Elementary (A ∩ i.toZFSet) (W.level (A ∩ i.toZFSet) i) A (W.level A W.κ.ord) := by
  have ord (c) : (p c).val.IsOrdinal := by
    obtain ⟨i, _, eq, _⟩ := cuts c
    rw [eq]
    exact ZFSet.isOrdinal_toZFSet i
  let q := W.retypePoints A p ord
  have val (c) : (q c).val = (p c).val := W.retypePoints_val A p ord c
  have atRank (c) : γ < (q c).val.rank ∧
      Elementary A (W.level A (q c).val.rank) A (W.level A W.κ.ord) := by
    obtain ⟨i, hi, eq, e⟩ := cuts c
    obtain ⟨_, hg, _, elem, _⟩ := W.interpretedPointCut E r hA hB hi e
    rw [val c, eq, Ordinal.rank_toZFSet]
    exact ⟨hg, elem⟩
  refine ⟨q, val, ⟨W.retypePoints_increasing A p ord inc,
    W.interpretedTail E r hA hB p ord tail, ord, fun c => (atRank c).1,
    fun c => (atRank c).2⟩, ?_⟩
  intro c
  obtain ⟨i, hi, eq, e⟩ := cuts c
  obtain ⟨hd, hg, cap, _, cut⟩ := W.interpretedPointCut E r hA hB hi e
  exact ⟨i, hi, eq, (val c).trans eq, hd, hg, cap, e, cut⟩

/-- Invoke goodness only for the packed predicate. The displayed two
embeddings have identical values, with a common index ordinal for each cut. -/
theorem packedEarlyPoints (E : d.ToType → d.ToType → Prop) (r : d.ToType)
    (hA : A ⊆ γ.toZFSet) (hB : W.A = TwoTracks.pack E r γ A) :
    ∃ (p : Index.{u} ↪ ↥W.X) (q : Index.{u} ↪ ↥(W.level A W.κ.ord)),
      (∀ i j, i < j → (p i).val ∈ (p j).val) ∧ TailType W.A p ∧
      (∀ c, (q c).val = (p c).val) ∧ EarlyPoints W.level A γ W.κ.ord q ∧
      ∀ c, ∃ i < W.κ.ord, (p c).val = i.toZFSet ∧ (q c).val = i.toZFSet ∧
        d < i ∧ γ < i ∧ A ∩ i.toZFSet = A ∧
        Elementary (W.A ∩ i.toZFSet) (W.level (W.A ∩ i.toZFSet) i) W.A W.X ∧
        Elementary (A ∩ i.toZFSet) (W.level (A ∩ i.toZFSet) i) A (W.level A W.κ.ord) := by
  have sub : W.A ⊆ W.κ.ord.toZFSet :=
    fun _ hx => Ordinal.toZFSet_monotone W.small.le (W.bound hx)
  obtain ⟨p, inc, tail, cuts⟩ := W.good W.A sub
  obtain ⟨q, val, early, both⟩ := W.interpretedSequence E r hA hB p inc tail cuts
  exact ⟨p, q, inc, tail, val, early, both⟩

/-- Package the same retyped embedding in the original Good definition. -/
theorem interpretedGood (E : d.ToType → d.ToType → Prop) (r : d.ToType)
    (hA : A ⊆ γ.toZFSet) (hB : W.A = TwoTracks.pack E r γ A) :
    Good W.level A W.κ.ord := by
  obtain ⟨_, q, _, _, _, early, both⟩ := W.packedEarlyPoints E r hA hB
  refine ⟨q, early.increasing, early.tail, ?_⟩
  intro c
  obtain ⟨i, hi, _, eq, _, _, _, _, e⟩ := both c
  exact ⟨i, hi, eq, e⟩

end IU.CardinalFoundation.Relative.Internal.World
