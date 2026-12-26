import LocalAlphabet1794

/-! Interpret the decoder and shared face graph in the generic extension.
All quantifiers below are ordinary quantifiers over the ground fragment
or its names, with membership and equality interpreted by the filter. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {κ : Cardinal.{u}}

def Reads (G : Generic M B) (I : Type u) (A : Name B) : Prop :=
  (∀ i : I, Has M i → ∃ y : Name B, Own M y ∧ In G (pair (check (Raw.label i)) y) A) ∧
  (∀ i : I, Has M i → ∀ x : Name B, Own M x → ∀ y : Name B, Own M y →
    In G (pair (check (Raw.label i)) x) A ∧ In G (pair (check (Raw.label i)) y) A → Same G x y)

theorem truth_reads (I : Type u) (A : Name B) :
    Truth (Raw.reads I A) (fun _ G => Reads G I A) :=
  (Truth.allS fun i : I => Truth.some fun y => Truth.atom (Raw.atKey A i y)).and
    (Truth.allS fun i : I => Truth.all fun x => Truth.all fun y =>
      ((Truth.atom (Raw.atKey A i x)).and (Truth.atom (Raw.atKey A i y))).imp
        (Truth.atom (beq x y)))

theorem read_values (I : Type u) :
    ∀ᶠ M in club, ∀ A : Name B, Own M A → ∀ i : I, Has M i →
      Own M (Raw.read A i) ∧ ∀ G : Generic M B, Reads G I A →
        In G (pair (check (Raw.label i)) (Raw.read A i)) A := by
  apply diagonal
  intro A
  apply diagonalS
  intro i
  have h := truth_reads I A
  unfold Truth at h
  filter_upwards [own (Raw.read A i),h] with M hm hr
  exact ⟨hm,fun G hg => G.mono (Raw.read_at le_rfl i) ((hr G).mpr hg)⟩

def Decodes (G : Generic M B) (D : Name B) (t : I → Name B) (y : Name B) : Prop :=
  In G (pair (graph t) y) D

def Decoder (G : Generic M B) (I : Type u) (κ : Cardinal.{u}) (D : Name B) : Prop :=
  ∀ t : I → Name B, Own M t → (∀ i, Has M i → In G (t i) (ord B κ)) →
    (∃ y : Name B, Own M y ∧ In G y (Cantor B) ∧ Decodes G D t y) ∧
    (∀ y : Name B, Own M y → ∀ z : Name B, Own M z →
      Decodes G D t y ∧ Decodes G D t z → Same G y z)

theorem truth_decoder (I : Type u) (κ : Cardinal.{u}) (D : Name B) :
    Truth (outputDecoder I κ (Cantor B) D) (fun _ G => Decoder G I κ D) :=
  Truth.all fun t : I → Name B =>
    (Truth.allS fun i => Truth.atom (mem (t i) (ord B κ))).imp
      ((Truth.some fun y => (Truth.atom (mem y (Cantor B))).and (Truth.atom (atTuple D t y))).and
        (Truth.all fun y => Truth.all fun z =>
          ((Truth.atom (atTuple D t y)).and (Truth.atom (atTuple D t z))).imp
            (Truth.atom (beq y z))))

variable [Nontrivial I] (X : I → Type u)

abbrev coord (x : Tuple X) : (faceSystem X).Entry := ⟨PUnit.unit,x⟩
abbrev key {τ : Ordinal.{u}} (j : τ.ToType) : τ.ToType × PUnit.{u+1} := (j,PUnit.unit)

def RealTable (G : Generic M B) (A : Name B) : Prop :=
  Reads G (faceSystem X).Entry A ∧
  ∀ x : Tuple X, Has M x → In G (Raw.read A (coord X x)) (Cantor B)

def Labeling (G : Generic M B) (κ : Cardinal.{u}) (F : Name B) : Prop :=
  Reads G (TaggedFace X) F ∧ ∀ a : TaggedFace X, Has M a → In G (Raw.read F a) (ord B κ)

def Represents (G : Generic M B) (κ : Cardinal.{u}) (D A : Name B) : Prop :=
  ∃ F : Name B, Own M F ∧ Labeling X G κ F ∧
    ∀ x : Tuple X, Has M x →
      Decodes G D (fun i => Raw.read F (tag X x i)) (Raw.read A (coord X x))

def Universal (G : Generic M B) (κ : Cardinal.{u}) (τ : Ordinal.{u}) : Prop :=
  ∃ L : Name B, Own M L ∧
    (Reads G (τ.ToType × PUnit.{u+1}) L ∧
      ∀ j : τ.ToType, Has M j → Decoder G I κ (Raw.read L (key j))) ∧
    ∀ A : Name B, Own M A → RealTable X G A →
      ∃ j : τ.ToType, Has M j ∧ Represents X G κ (Raw.read L (key j)) A

theorem truth_entries (f : (faceSystem X).Entry → B) :
    Truth (⨅ a, f a) (fun M G => ∀ x : Tuple X, Has M x → G.holds (f (coord X x))) := by
  have e : (⨅ a, f a) = ⨅ x, f (coord X x) := by
    apply le_antisymm (le_iInf fun x => iInf_le f (coord X x))
    refine le_iInf ?_
    rintro ⟨⟨⟩,x⟩
    exact iInf_le _ x
  rw [e]
  exact Truth.allS fun x => Truth.atom _

theorem truth_table (A : Name B) :
    Truth (outputTable (faceSystem X).Entry (Cantor B) A) (fun _ G => RealTable X G A) :=
  (truth_reads _ A).and (truth_entries X (fun x => mem (Raw.read A x) (Cantor B)))

omit [Nontrivial I] in
theorem truth_label (κ : Cardinal.{u}) (F : Name B) :
    Truth (typed (TaggedFace X) κ F) (fun _ G => Labeling X G κ F) :=
  (truth_reads _ F).and (Truth.allS fun a => Truth.atom (mem (Raw.read F a) (ord B κ)))

theorem truth_rep (κ : Cardinal.{u}) {τ : Ordinal.{u}} (L A : Name B) (j : τ.ToType) :
    Truth (⨆ F, (faceSystem X).witness κ L A j F)
      (fun _ G => Represents X G κ (Raw.read L (key j)) A) :=
  Truth.some fun F => (truth_label X κ F).and (truth_entries X fun x =>
    atTuple (Raw.read L (j,x.1)) (fun i => Raw.read F ((faceSystem X).key x i)) (Raw.read A x))

theorem truth_list (κ : Cardinal.{u}) (τ : Ordinal.{u}) (L : Name B) :
    Truth (outputList (faceSystem X) κ (Cantor B) τ L) (fun M G =>
      Reads G (τ.ToType × PUnit.{u+1}) L ∧
        ∀ j : τ.ToType, Has M j → Decoder G I κ (Raw.read L (key j))) := by
  have e (j : τ.ToType) :
      (⨅ d : (faceSystem X).decoder, outputDecoder ((faceSystem X).slot d) κ
        (Cantor B) (Raw.read L (j,d))) =
        outputDecoder I κ (Cantor B) (Raw.read L (key j)) := by
    refine le_antisymm (iInf_le _ PUnit.unit) (le_iInf ?_)
    rintro ⟨⟩
    exact le_rfl
  unfold outputList
  simp_rw [e]
  exact (truth_reads _ L).and (Truth.allS fun j => truth_decoder I κ _)

theorem truth_universal (κ : Cardinal.{u}) (τ : Ordinal.{u}) :
    Truth (outputTruth (faceSystem X) κ (Cantor B) τ) (fun _ G => Universal X G κ τ) :=
  Truth.some fun L => (truth_list X κ τ L).and
    (Truth.all fun A => (truth_table X A).imp (Truth.someS fun j => truth_rep X κ L A j))

end IU1794.Extension
end
