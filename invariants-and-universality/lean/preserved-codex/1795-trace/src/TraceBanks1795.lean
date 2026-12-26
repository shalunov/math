import TraceReading1795

/-! Relate the *internal* list order to arbitrary smaller external sets.
An initial segment of the traced well-order contains enough indices.
This does not say that an arbitrary bank on those indices is a name. -/
noncomputable section
namespace IU1795
open Cardinal Filter IU1631 IU1794 IU1794.Extension IU1632 EastonBV EastonBV.Name
universe u
variable {B I J : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ q : Cardinal.{u}} {G : Generic M B}

def prior {j : Color q} (i : Color q) (h : i < j) : j.toOrd.val.ToType :=
  Ordinal.ToType.mk ⟨i.toOrd.val,Ordinal.ToType.mk.symm.lt_iff_lt.mpr h⟩

def Segments (M : Hull.{u}) (q : Cardinal.{u}) : Prop :=
  ∀ j : Trace M (Color q), ∀ i : Trace M (Color q), ∀ h : i < j,
    Has M (prior i.val (j := j.val) h)

theorem segments (q : Cardinal.{u}) : ∀ᶠ M in club, Segments M q := by
  have h : ∀ᶠ M in club, ∀ j : Color q, Has M j → ∀ i : Color q, Has M i →
      ∀ e : i < j, Has M (prior i e) := by
    apply diagonalS
    intro j
    apply diagonalS
    intro i
    by_cases ij : i < j
    · exact (has (prior i ij)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ e => (ij e).elim
  exact h.mono fun _ hm j i => hm j.val j.property i.val i.property

theorem Segments.index (s : Segments M q) (hJ : #J < size M q) :
    ∃ j : Trace M (Color q), Nonempty (J ↪ Trace M j.val.toOrd.val.ToType) := by
  let T := Trace M (Color q)
  have lt : (#J).ord < Ordinal.type (α := T) (· < ·) :=
    (ord_lt_ord.mpr hJ).trans_le (ord_le_type _)
  obtain ⟨j,hj⟩ := Ordinal.typein_surj _ lt
  have eq : #({i : T // i < j}) = #J := by
    rw [← Ordinal.card_typein (r := (· < ·)),hj,card_ord]
  obtain ⟨e⟩ := Cardinal.eq.mp eq
  let f : {i : T // i < j} → Trace M j.val.toOrd.val.ToType :=
    fun i => ⟨prior i.val.val i.property,s j i.val i.property⟩
  have fi : Function.Injective f := by
    intro a b h
    have he := congrArg Subtype.val h
    have hh := (@Ordinal.ToType.mk j.val.toOrd.val).injective he
    have ho := congrArg Subtype.val hh
    exact Subtype.ext (Subtype.ext (Ordinal.ToType.mk.symm.injective
      (Subtype.ext ho)))
  exact ⟨j,⟨e.symm.toEmbedding.trans ⟨f,fi⟩⟩⟩

/-- External graph availability, separately for decoder arrays and labels.
Neither condition mentions target tables, universality, or guests. -/
def BankGraphs (G : Generic M B) (κ : Cardinal.{u}) (I : Type u) : Prop :=
  ∀ (j : Trace M (Color (2 ^ κ))) (D : Trace M j.val.toOrd.val.ToType → Rule M κ I),
  ∃ L : Name B, Own M L ∧ Reads G (j.val.toOrd.val.ToType × PUnit.{u+1}) L ∧
    (∀ z : j.val.toOrd.val.ToType, Has M z → Decoder G I κ (Raw.read L (key z))) ∧
    ∀ z, D z = decode G κ (Raw.read L (key z.val))

theorem listFromGraphs (s : Segments M (2 ^ κ)) (h : BankGraphs G κ I)
    (D : J → Rule M κ I) (hj : #J < size M (2 ^ κ)) : Listed G κ D := by
  classical
  obtain ⟨j,⟨e⟩⟩ := s.index hj
  let d (z : Trace M j.val.toOrd.val.ToType) : Rule M κ I :=
    if u : ∃ i, e i = z then D u.choose else fun _ => ∅
  obtain ⟨L,hl,hr,hd,he⟩ := h j d
  refine ⟨j,L,hl,hr,hd,fun i => ⟨e i,?_⟩⟩
  have hi : ∃ a, e a = e i := ⟨i,rfl⟩
  rw [← he,show d (e i) = D hi.choose from dite_eq_left hi,e.injective hi.choose_spec]

variable [Nontrivial I] (X : I → Type u)

def LabelGraphs (G : Generic M B) (κ : Cardinal.{u}) : Prop :=
  ∀ f : TaggedFace (Axes X M) → Color (size M κ), Supported X G κ f

/-- A literal ordinary omitted table at one arity. No generic-model
identification is hidden in the result or in the decoder type. -/
theorem taggedAt (h : InterpretedFaces G κ θ X) (s : Segments M (2 ^ κ))
    (banks : BankGraphs G κ I) (labels : LabelGraphs X G κ)
    (D : J → Rule M κ I) (hj : #J < size M (2 ^ κ)) :
    ∃ T : Tuple (Axes X M) → RealSet M,
      ∀ i, ¬ ReadsFaces (Axes X M) (size M κ) (D i) T := by
  obtain ⟨T,_,bad⟩ := counterexample X h (listFromGraphs s banks D hj)
  exact ⟨T,fun i ⟨f,he⟩ => bad i f he (labels f)⟩

/-- In particular, when the label graphs are available, *any* ordinary
covering bank below the traced index size fails array representation. -/
theorem unlistedOfCover (h : InterpretedFaces G κ θ X)
    (D : J → Rule M κ I)
    (cov : ∀ T, ∃ i, ReadsFaces (Axes X M) (size M κ) (D i) T)
    (labels : LabelGraphs X G κ) : ¬ Listed G κ D := by
  intro hd
  obtain ⟨T,_,bad⟩ := counterexample X h hd
  obtain ⟨i,f,he⟩ := cov T
  exact bad i f he (labels f)

end IU1795
