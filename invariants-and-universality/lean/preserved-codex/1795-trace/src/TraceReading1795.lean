import TraceCardinals1795

/-! Compare the donor's OrdinaryRep with the actual tagged readout.
Keep the graph witness visible. A bare function need not have one. -/
noncomputable section
namespace IU1795
open Cardinal Filter IU1631 IU1794 IU1794.Extension IU1632 EastonBV EastonBV.Name
universe u
variable {B I J : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

def labelEquiv (M : Hull.{u}) (κ : Cardinal.{u}) :
    Color (size M κ) ≃ Trace M (Color κ) :=
  (Cardinal.eq.mp (mk_ord_toType (size M κ))).some

abbrev Rule (M : Hull.{u}) (κ : Cardinal.{u}) (I : Type u) :=
  (I → Color (size M κ)) → RealSet M

def decode (G : Generic M B) (κ : Cardinal.{u}) (D : Name B) : Rule M κ I :=
  fun t => evaluate G D (labelEquiv M κ ∘ t)

variable [Nontrivial I] (X : I → Type u)

/-- All names are evaluated with the same G. -/
def table (G : Generic M B) (A : Name B) (x : Tuple (Axes X M)) : RealSet M :=
  bits G (Raw.read A (coord X (forget X x)))

def Supported (G : Generic M B) (κ : Cardinal.{u})
    (f : TaggedFace (Axes X M) → Color (size M κ)) : Prop :=
  ∃ F : Name B, Own M F ∧ Labeling X G κ F ∧ ∀ a,
    Same G (Raw.read F (forgetFace X a)) (checked B (labelEquiv M κ (f a)).val)

theorem reading_iff (A D : Name B) :
    OrdinaryRep X G κ D A ↔
    ∃ f : TaggedFace (Axes X M) → Color (size M κ), Supported X G κ f ∧
      ∀ x, decode G κ D (fun i => f (tag (Axes X M) x i)) = table X G A x := by
  constructor
  · rintro ⟨F,hF,hl,g,hg,he⟩
    refine ⟨(labelEquiv M κ).symm ∘ g,⟨F,hF,hl,?_⟩,?_⟩
    · simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hg
    · intro x
      simpa only [decode,Function.comp_def,Equiv.apply_symm_apply,table] using he x
  · rintro ⟨f,⟨F,hF,hl,hg⟩,he⟩
    exact ⟨F,hF,hl,labelEquiv M κ ∘ f,hg,he⟩

theorem table_value (h : InterpretedFaces G κ θ X) {A : Name B}
    (ha : Own M A) (hr : RealTable X G A) (x : Tuple (Axes X M)) :
    ∃ a : ImagePower G ℵ₀, a.val = table X G A x := by
  have hx := (h.domains.tuple (forget X x)).mpr fun i => (x i).property
  exact ⟨⟨_,_,h.domains.readTable A ha _ hx,hr.2 _ hx,rfl⟩,rfl⟩

theorem decoder_value (h : InterpretedFaces G κ θ X) {D : Name B}
    (hd : Decoder G I κ D) (t : I → Color (size M κ)) :
    ∃ a : ImagePower G ℵ₀, a.val = decode G κ D t := by
  obtain ⟨y,⟨hy,hmem,_⟩,e⟩ := total h.semantics hd (labelEquiv M κ ∘ t)
  exact ⟨⟨_,y,hy,hmem,rfl⟩,e.symm⟩

/-- The attained bank covers all represented tables as ordinary functions.
Its external index type is the trace of the named upper ordinal. -/
theorem upper (h : InterpretedFaces G κ θ X) :
    ∃ D : Trace M (Color (2 ^ κ)) → Rule M κ I,
      (∀ j t, ∃ a : ImagePower G ℵ₀, a.val = D j t) ∧
      ∀ A : Name B, Own M A → RealTable X G A →
        ∃ j, ReadsFaces (Axes X M) (size M κ) (D j) (table X G A) := by
  obtain ⟨L,_,⟨_,hd⟩,hc⟩ := h.upper
  refine ⟨fun j => decode G κ (Raw.read L (key j.val)),
    fun j t => decoder_value X h (hd _ j.property) t,fun A ha ht => ?_⟩
  obtain ⟨j,hj,r⟩ := hc A ha ht
  obtain ⟨f,_,e⟩ := (reading_iff X _ _).mp r
  exact ⟨⟨j,hj⟩,f,e⟩

/-- A given family occurs in a single represented list of length below
the internal minimum. Only pointwise decoder evaluation is required.
There is no condition about representing or omitting target tables. -/
def Listed (G : Generic M B) (κ : Cardinal.{u}) (D : J → Rule M κ I) : Prop :=
  ∃ j : Trace M (Color (2 ^ κ)), ∃ L : Name B, Own M L ∧
    Reads G (j.val.toOrd.val.ToType × PUnit.{u+1}) L ∧
    (∀ z : j.val.toOrd.val.ToType, Has M z → Decoder G I κ (Raw.read L (key z))) ∧
    ∀ i, ∃ z : Trace M j.val.toOrd.val.ToType, D i = decode G κ (Raw.read L (key z.val))

/-- A simultaneous omitted table, with precisely the labeling domain
on which the interpreted lower bound has force. -/
theorem omitListed (h : InterpretedFaces G κ θ X) {D : J → Rule M κ I}
    (hd : Listed G κ D) :
    ∃ A : Name B, Own M A ∧ RealTable X G A ∧
      ∀ i, ∀ f : TaggedFace (Axes X M) → Color (size M κ), Supported X G κ f →
        ¬ ∀ x, D i (fun t => f (tag (Axes X M) x t)) = table X G A x := by
  obtain ⟨j,L,hL,hr,hdec,located⟩ := hd
  by_contra! bad
  apply h.lower j.val j.property
  refine ⟨L,hL,⟨hr,hdec⟩,fun A ha ht => ?_⟩
  obtain ⟨i,f,hf,he⟩ := bad A ha ht
  obtain ⟨z,hz⟩ := located i
  rw [hz] at he
  exact ⟨z.val,z.property,(reading_iff X _ _).mpr ⟨f,hf,he⟩⟩

/-- Even without a fullness hypothesis, every successful ordinary
readout of this particular counterexample has an unrepresented label graph. -/
theorem counterexample (h : InterpretedFaces G κ θ X) {D : J → Rule M κ I}
    (hd : Listed G κ D) :
    ∃ T : Tuple (Axes X M) → RealSet M,
      (∀ x, ∃ a : ImagePower G ℵ₀, a.val = T x) ∧
      ∀ i, ∀ f : TaggedFace (Axes X M) → Color (size M κ),
        (∀ x, D i (fun t => f (tag (Axes X M) x t)) = T x) → ¬ Supported X G κ f := by
  obtain ⟨A,ha,ht,miss⟩ := omitListed X h hd
  exact ⟨table X G A,table_value X h ha ht,fun i f eq hrep => miss i f hrep eq⟩

end IU1795
