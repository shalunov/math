import OrdinaryValues1794

/-! A pointwise reading of the generic theorem. Every decoder has an
ordinary function on the product of interpreted ordinals. Each witness
uses a single function on the tagged faces, interpreted from its graph. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

def input (B : Type u) [CompleteBooleanAlgebra B] (t : I → Trace M (Color κ)) :
    I → Name B := fun i => checked B (t i).val

def Out (G : Generic M B) (D : Name B) (t : I → Trace M (Color κ)) (y : Name B) :=
  Own M y ∧ In G y (Cantor B) ∧ Decodes G D (input B t) y

def evaluate (G : Generic M B) (D : Name B) (t : I → Trace M (Color κ)) : RealSet M := by
  classical
  exact if h : ∃ y, Out G D t y then bits G h.choose else ∅

structure Sound (G : Generic M B) (I : Type u) (κ : Cardinal.{u}) : Prop where
  labels : Roster G κ
  reals : SeparatesReals G
  inputs : ∀ t : I → Trace M (Color κ), Own M (input B t)

theorem sound [Fintype I] (κ : Cardinal.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M B, Sound G I κ := by
  filter_upwards [roster (B := B) κ,world_extensional (B := B),full_power (B := B) ℵ₀,
    roster (B := B) ℵ₀,finite_input (I := I) (κ := κ) (B := B)] with M h he hp hr ht G
  exact ⟨h G,separates (he G) (hp G) (hr G),fun t => ht _ (fun i => (t i).property)⟩

theorem total {D : Name B} (h : Sound G I κ) (hd : Decoder G I κ D)
    (t : I → Trace M (Color κ)) :
    ∃ y, Out G D t y ∧ evaluate G D t = bits G y := by
  have ht : ∀ i, Has M i → In G (input B t i) (ord B κ) :=
    fun i _ => G.mono (checkedRoster_mem_at κ.ord (t i).val).ge G.top
  have hy : ∃ y, Out G D t y := (hd _ (h.inputs t) ht).1
  exact ⟨_,hy.choose_spec,by rw [evaluate,dite_eq_left hy]⟩

theorem eval_iff [Fintype I] {D a : Name B} (h : Sound G I κ) (hd : Decoder G I κ D)
    (t : I → Trace M (Color κ)) (s : I → Name B)
    (hs : ∀ i, Same G (s i) (input B t i)) (ha : Own M a) (hr : In G a (Cantor B)) :
    evaluate G D t = bits G a ↔ Decodes G D s a := by
  obtain ⟨y,⟨hy,hry,hy'⟩,e⟩ := total h hd t
  rw [e,← h.reals y hy hry a ha hr]
  have ht : ∀ i, Has M i → In G (input B t i) (ord B κ) :=
    fun i _ => G.mono (checkedRoster_mem_at κ.ord (t i).val).ge G.top
  exact ⟨fun he => move_decodes hy' (fun i => Same.symm (hs i)) he,fun hx =>
    (hd _ (h.inputs t) ht).2 _ hy _ ha ⟨hy',move_decodes hx hs (reflexive _ _)⟩⟩

variable [Nontrivial I] (X : I → Type u)
abbrev Axes (M : Hull.{u}) := fun i => Trace M (X i)
def forget (x : Tuple (Axes X M)) : Tuple X := fun i => (x i).val
def forgetFace (a : TaggedFace (Axes X M)) : TaggedFace X :=
  ⟨a.1,fun i => (a.2 i).val⟩

structure Closed (M : Hull.{u}) (B : Type u) [CompleteBooleanAlgebra B] : Prop where
  tuple : ∀ x : Tuple X, Has M x ↔ ∀ i, Has M (x i)
  face : ∀ a : TaggedFace (Axes X M), Has M (forgetFace X a)
  readFace : ∀ F : Name B, Own M F → ∀ a : TaggedFace X, Has M a → Own M (Raw.read F a)
  readTable : ∀ A : Name B, Own M A → ∀ x : Tuple X, Has M x →
    Own M (Raw.read A (coord X x))

theorem closed [Fintype I] : ∀ᶠ M in club, Closed X M B := by
  classical
  have hf : ∀ᶠ M in club, ∀ i : I, ∀ a : Face X i, (∀ j, Has M (a j)) →
      Has M (⟨i,a⟩ : TaggedFace X) := by
    apply each
    intro i
    filter_upwards [finite_tuple (fun j : {j : I // j ≠ i} => X j.val),
      diagonalS (fun a : Face X i => has (⟨i,a⟩ : TaggedFace X))] with M ht h a ha
    exact h a ((ht a).mpr ha)
  have hF := diagonal fun F : Name B => diagonalS fun a : TaggedFace X => own (Raw.read F a)
  have hA := diagonal fun A : Name B => diagonalS fun x : Tuple X => own (Raw.read A (coord X x))
  filter_upwards [finite_tuple X,hf,hF,hA] with M ht h h' h''
  exact ⟨ht,fun a => h _ (fun j => (a.2 j).val) (fun j => (a.2 j).property),h',h''⟩

def OrdinaryRep (G : Generic M B) (κ : Cardinal.{u}) (D A : Name B) : Prop :=
  ∃ F : Name B, Own M F ∧ Labeling X G κ F ∧
    ∃ f : TaggedFace (Axes X M) → Trace M (Color κ),
      (∀ a, Same G (Raw.read F (forgetFace X a)) (checked B (f a).val)) ∧
      ∀ x : Tuple (Axes X M), evaluate G D (fun i => f (tag (Axes X M) x i)) =
        bits G (Raw.read A (coord X (forget X x)))

theorem ordinary_rep [Fintype I] (hc : Closed X M B) (hs : Sound G I κ)
    {A D : Name B} (ha : Own M A) (ht : RealTable X G A) (hd : Decoder G I κ D) :
    OrdinaryRep X G κ D A ↔ Represents X G κ D A := by
  have eval (F : Name B) (f : TaggedFace (Axes X M) → Trace M (Color κ))
      (hf : ∀ a, Same G (Raw.read F (forgetFace X a)) (checked B (f a).val))
      (x : Tuple (Axes X M)) :
      evaluate G D (fun i => f (tag (Axes X M) x i)) =
        bits G (Raw.read A (coord X (forget X x))) ↔
        Decodes G D (fun i => Raw.read F (tag X (forget X x) i))
          (Raw.read A (coord X (forget X x))) := by
    have hx := (hc.tuple (forget X x)).mpr fun i => (x i).property
    exact eval_iff hs hd _ _ (fun i => hf (tag (Axes X M) x i))
      (hc.readTable _ ha _ hx) (ht.2 _ hx)
  constructor
  · rintro ⟨F,hF,hl,f,hf,e⟩
    refine ⟨_,hF,hl,fun x hx => ?_⟩
    let y : Tuple (Axes X M) := fun i => ⟨x i,(hc.tuple x).mp hx i⟩
    exact (eval F f hf y).mp (e y)
  · rintro ⟨F,hF,hl,e⟩
    have choose_label (a : TaggedFace (Axes X M)) :
        ∃ i : Trace M (Color κ), Same G (Raw.read F (forgetFace X a)) (checked B i.val) :=
      (hs.labels.2 _ (hc.readFace _ hF _ (hc.face a))).mp (hl.2 _ (hc.face a))
    choose f hf using choose_label
    exact ⟨_,hF,hl,f,hf,fun x => (eval F f hf x).mpr
      (e _ ((hc.tuple _).mpr fun i => (x i).property))⟩

def OrdinaryUniversal (G : Generic M B) (κ : Cardinal.{u}) (τ : Ordinal.{u}) : Prop :=
  ∃ L : Name B, Own M L ∧
    (Reads G (τ.ToType × PUnit.{u+1}) L ∧
      ∀ j : τ.ToType, Has M j → Decoder G I κ (Raw.read L (key j))) ∧
    ∀ A : Name B, Own M A → RealTable X G A →
      ∃ j : τ.ToType, Has M j ∧ OrdinaryRep X G κ (Raw.read L (key j)) A

theorem ordinary_iff [Fintype I] (hc : Closed X M B) (hs : Sound G I κ) (τ : Ordinal.{u}) :
    OrdinaryUniversal X G κ τ ↔ Universal X G κ τ := by
  constructor
  · rintro ⟨L,hL,hl,h⟩
    refine ⟨_,hL,hl,fun A ha ht => ?_⟩
    obtain ⟨j,hj,he⟩ := h A ha ht
    exact ⟨_,hj,(ordinary_rep X hc hs ha ht (hl.2 j hj)).mp he⟩
  · rintro ⟨L,hL,hl,h⟩
    refine ⟨_,hL,hl,fun A ha ht => ?_⟩
    obtain ⟨j,hj,he⟩ := h A ha ht
    exact ⟨_,hj,(ordinary_rep X hc hs ha ht (hl.2 j hj)).mpr he⟩

end IU1794.Extension
end
