import MarkerSpec

/-! Complete finite types for the base step of `ind:test`.
Truth coordinates form a closed Cantor code. In the countable ultrapower
every type is realized and one-point extensions transfer between tuples
with the same code. -/

open FirstOrder FirstOrder.Language Filter
open scoped FirstOrder

namespace IU.Ch5.Marker

variable {L : Language.{0,0}} [Countable L.Symbols]
  {B : Type} [L.Structure B] [Nonempty B]

private theorem eventually_iff_fixed {P : Prop} {q : ℕ → Prop}
    (h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), P ↔ q n) :
    P ↔ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), q n := by
  refine ⟨fun hp => h.mono fun _ e => e.mp hp, fun hq => ?_⟩
  obtain ⟨_,he,hn⟩ := (h.and hq).exists
  exact he.mpr hn

/-- Every complete finite type has a realizing tuple in the ultrapower.
Completeness transfers each finite list of tests to the original model. -/
private theorem all_types (T : L.Theory) [B ⊨ T] [Up B ⊨ T]
    (complete : T.IsComplete) (n : ℕ) :
    Function.Surjective (T.typeOf : (Fin n → Up B) → T.CompleteType (Fin n)) := by
  intro p
  obtain ⟨N,x,rfl⟩ := T.exists_modelType_is_realized_in p
  let test (φ : L.Formula (Fin n)) (v : Fin n → B) := φ.Realize x ↔ φ.Realize v
  have fs (s : Finset (L.Formula (Fin n))) : ∃ v, ∀ φ ∈ s, test φ v := by
    obtain ⟨v,hv⟩ := transfer_tests (complete.models_elementarily_equivalent N B)
      (fun i : ↥s => i.val) x
    exact ⟨v,fun φ hφ => hv ⟨φ,hφ⟩⟩
  obtain ⟨v,hv⟩ := realize test fs
  let rep := Quotient.mk ((hyperfilter ℕ : Filter ℕ).productSetoid (fun _ => B))
  refine ⟨rep ∘ v, SetLike.ext fun ψ => ?_⟩
  rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
  let φ := Formula.equivSentence.symm ψ
  exact (Ultraproduct.realize_formula_cast (M := fun _ => B) (u := hyperfilter ℕ) φ v).trans
    (eventually_iff_fixed (hv φ)).symm

/-- Transfer the extension type, using one existential formula for each
finite signed list and countable realization over the tuple of parameters. -/
private theorem extend_tuple {n : ℕ} (x y : Fin n → Up B)
    (same : ∀ φ : L.Formula (Fin n), φ.Realize x ↔ φ.Realize y) (z : Up B) :
    ∃ w : Up B, ∀ φ : L.Formula (Fin (n+1)),
      φ.Realize (Fin.cons z x) ↔ φ.Realize (Fin.cons w y) := by
  classical
  let rep := Quotient.mk ((hyperfilter ℕ : Filter ℕ).productSetoid (fun _ => B))
  choose v hv using fun i => (show ∃ t, rep t = y i from Quotient.mk_surjective _)
  have eq : rep ∘ v = y := funext hv
  subst y
  let K := L.Formula (Fin (n+1))
  let test (φ : K) (u : Fin n → B) (b : Unit → B) :=
    φ.Realize (Fin.cons z x) ↔ φ.Realize (Fin.cons (b ()) u)
  have fs (s : Finset K) : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ),
      ∃ b : Unit → B, ∀ φ ∈ s, test φ (fun i => v i j) b := by
    let signed (i : ↥s) := if i.val.Realize (Fin.cons z x) then i.val else i.val.not
    let rename : Fin (n+1) → Fin n ⊕ Unit := Fin.cons (.inr ()) Sum.inl
    let S := ((Formula.iInf signed).relabel rename).iExs Unit
    have sat {M : Type} [L.Structure M] (u : Fin n → M) :
        S.Realize u ↔ ∃ b : Unit → M, ∀ i, (signed i).Realize (Fin.cons (b ()) u) := by
      simp only [S, Formula.realize_iExs, Formula.realize_relabel, Formula.realize_iInf,
        rename, Fin.comp_cons, Sum.elim_inr, Sum.elim_comp_inl]
    have sx : S.Realize x := by
      refine (sat x).mpr ⟨fun _ => z,fun i => ?_⟩
      by_cases h : i.val.Realize (Fin.cons z x) <;> simp [signed,h]
    have sy := (Ultraproduct.realize_formula_cast (M := fun _ => B)
      (u := hyperfilter ℕ) S v).mp ((same S).mp sx)
    filter_upwards [sy] with j hj
    obtain ⟨b,hb⟩ := (sat _).mp hj
    refine ⟨b,fun φ hφ => ?_⟩
    by_cases h : φ.Realize (Fin.cons z x) <;>
      simpa [signed,test,h] using hb ⟨φ,hφ⟩
  obtain ⟨b,hb⟩ := realizeOver v test fs
  refine ⟨rep (b ()),fun φ => ?_⟩
  let u : Fin (n+1) → ℕ → B := Fin.cons (b ()) v
  have los : φ.Realize (rep ∘ u) ↔ ∀ᶠ j in (hyperfilter ℕ : Filter ℕ),
      φ.Realize (fun i => u i j) :=
    Ultraproduct.realize_formula_cast (M := fun _ => B) (u := hyperfilter ℕ) φ u
  have lhs : rep ∘ u = Fin.cons (rep (b ())) (rep ∘ v) := Fin.comp_cons rep (b ()) v
  have rhs (j : ℕ) : (fun i => u i j) =
      (Fin.cons (b () j) (fun i => v i j) : Fin (n+1) → B) :=
    Fin.comp_cons (fun a : ℕ → B => a j) (b ()) v
  refine (eventually_iff_fixed (hb φ)).trans ?_
  simp only [lhs,rhs] at los
  exact los.symm

/-- Boolean truth tables identify each space of complete types with a
closed subset of Cantor space. All formula tests and projections are
continuous on the entire code space. -/
theorem codes (T : L.Theory) [B ⊨ T] (complete : T.IsComplete)
    (n : ℕ) (hu : ¬ Countable (T.CompleteType (Fin n))) :
    ∃ D : Coding L (Up B), ¬(Set.range (D.code n)).Countable := by
  classical
  have : Up B ⊨ T := up_model T
  have enums (m : ℕ) : ∃ a : ℕ → L.Formula (Fin m), Function.Surjective a := by
    have : Nonempty (L.Formula (Fin m)) := ⟨⊤⟩
    exact exists_surjective_nat _
  choose a onto using enums
  choose num hnum using fun m => (onto m).hasRightInverse
  let encode (m : ℕ) (p : T.CompleteType (Fin m)) : RealCode :=
    fun j => (T.typesWith (Formula.equivSentence (a m j))).boolIndicator p
  have bit (m : ℕ) (p : T.CompleteType (Fin m)) (j : ℕ) :
      encode m p j = true ↔ Formula.equivSentence (a m j) ∈ p :=
    (Set.mem_iff_boolIndicator _ _).symm
  have cont (m : ℕ) : Continuous (encode m) :=
    continuous_pi fun _ => (continuous_boolIndicator_iff_isClopen _).mpr
      (CompleteType.isClopen_typesWith _)
  have inj (m : ℕ) : Function.Injective (encode m) := by
    intro p q h
    apply SetLike.ext
    intro ψ
    obtain ⟨j,hj⟩ := onto m (Formula.equivSentence.symm ψ)
    have hj' : Formula.equivSentence (a m j) = ψ := by rw [hj,Equiv.apply_symm_apply]
    rw [← hj',← bit,← bit,h]
  let code (m : ℕ) (x : Fin m → Up B) := encode m (T.typeOf x)
  have range (m : ℕ) : Set.range (code m) = Set.range (encode m) := by
    ext q
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨T.typeOf x,rfl⟩
    · rintro ⟨p,rfl⟩
      obtain ⟨x,hx⟩ := all_types (B := B) T complete m p
      exact ⟨x,congrArg (encode m) hx⟩
  have truth (m : ℕ) (x : Fin m → Up B) (j : ℕ) :
      code m x j = true ↔ (a m j).Realize x :=
    (bit m _ _).trans Theory.CompleteType.formula_mem_typeOf
  have read (m : ℕ) (φ : L.Formula (Fin m)) (x : Fin m → Up B) :
      code m x (num m φ) = true ↔ φ.Realize x := by
    rw [truth,hnum m φ]
  have equal (m : ℕ) (x y : Fin m → Up B) :
      code m x = code m y ↔ ∀ φ : L.Formula (Fin m), φ.Realize x ↔ φ.Realize y := by
    constructor
    · intro h φ
      rw [← read m φ x, ← read m φ y,h]
    · intro h
      funext j
      exact Bool.eq_iff_iff.mpr ((truth m x j).trans ((h _).trans (truth m y j).symm))
  let proj {m k : ℕ} (r : Fin k → Fin m) (p : RealCode) : RealCode :=
    fun j => p (num m ((a k j).relabel r))
  have project {m k : ℕ} (r : Fin k → Fin m) (x : Fin m → Up B) :
      proj r (code m x) = code k (x ∘ r) := by
    funext j
    apply Bool.eq_iff_iff.mpr
    exact (read m ((a k j).relabel r) x).trans
      (Formula.realize_relabel.trans (truth k (x ∘ r) j).symm)
  let D : Coding L (Up B) := {
    code := code
    closed := fun m => by rw [range]; exact (isCompact_range (cont m)).isClosed
    equal := equal
    test := fun m φ p => p (num m φ)
    continuous_test := fun m φ => continuous_apply (num m φ)
    truth := read
    proj := proj
    continuous_proj := fun _ => continuous_pi fun _ => continuous_apply _
    project := project
    extend := by
      intro m x y h z
      obtain ⟨w,hw⟩ := extend_tuple x y ((equal m x y).mp h) z
      exact ⟨w,(equal _ _ _).mpr hw⟩
  }
  refine ⟨D,fun small => hu ?_⟩
  change (Set.range (code n)).Countable at small
  rw [range] at small
  have := small.to_subtype
  let w (p : T.CompleteType (Fin n)) : Set.range (encode n) := ⟨encode n p,p,rfl⟩
  have hw : Function.Injective w := fun _ _ h => inj n (congrArg Subtype.val h)
  exact hw.countable

end IU.Ch5.Marker

#print axioms IU.Ch5.Marker.codes
