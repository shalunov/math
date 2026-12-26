import InternalKeys1794

/-! Arrays of arbitrary internal decoders and their exact domains.
Normalize each decoder graph before making the array graph. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

variable {τ : Ordinal.{u}} {D L : Name B}

abbrev slots (τ : Ordinal.{u}) := τ.ToType × PUnit.{u+1}
def inputs (B : Type u) [CompleteBooleanAlgebra B] (I : Type u) (κ : Cardinal.{u}) :=
  space (keys B I) (ord B κ)
def decoders (B : Type u) [CompleteBooleanAlgebra B] (I : Type u) (κ : Cardinal.{u}) :=
  space (inputs B I κ) (Cantor B)
def banks (B : Type u) [CompleteBooleanAlgebra B] (I : Type u) (κ : Cardinal.{u})
    (τ : Ordinal.{u}) := space (keys B (slots τ)) (decoders B I κ)
def trim (I : Type u) (κ : Cardinal.{u}) (D : Name B) :=
  restrictGraph (inputs B I κ) (Cantor B) D
def clean (I : Type u) (κ : Cardinal.{u}) (τ : Ordinal.{u}) (L : Name B) :=
  fun k : slots τ => trim I κ (Raw.read L k)

structure Frame (G : Generic M B) (I : Type u) (κ : Cardinal.{u}) : Prop where
  laws : Laws G
  ext : Extensional G
  index : Access G I
  k : Own M (ord B κ)
  c : Own M (Cantor B)
  all : ∀ i : I, Has M i
  sound : Sound G I κ

theorem frame [Fintype I] (κ : Cardinal.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M B, Frame G I κ := by
  filter_upwards [laws (B := B),world_extensional (B := B),access (B := B) I,
    own (ord B κ),own (Cantor B),each (fun M i => Has M i) (fun i : I => has i),
    sound (B := B) (I := I) κ] with M hl he hi hk hc ha hs G
  exact ⟨hl G,he G,hi G,hk,hc,ha,hs G⟩

structure Indexing (G : Generic M B) (I : Type u) (κ : Cardinal.{u}) (τ : Ordinal.{u}) :
    Prop where
  access : Access G (slots τ)
  inKey : ∀ i : τ.ToType, Has M i → Has M (key i)
  outKey : ∀ i : slots τ, Has M i → Has M i.1
  norm : ∀ L : Name B, Own M L → Own M (clean I κ τ L)

theorem indexing (I : Type u) (κ : Cardinal.{u}) (τ : Ordinal.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M B, Indexing G I κ τ := by
  filter_upwards [access (B := B) (slots τ),diagonalS (fun i : τ.ToType => has (key i)),
    diagonalS (fun i : slots τ => has i.1),diagonal (fun L : Name B => own (clean I κ τ L))]
    with M h hi ho hc G
  exact ⟨h G,hi,ho,hc⟩

namespace Frame

variable (r : Frame G I κ)
include r

theorem inputOwn : Own M (inputs B I κ) := (r.laws.funs _ r.index.named _ r.k).1

theorem decoderOwn : Own M (decoders B I κ) := (r.laws.funs _ r.inputOwn _ r.c).1

theorem tuple_mem {t : I → Name B} (ht : Own M t)
    (h : ∀ i, Has M i → In G (t i) (ord B κ)) :
    In G (graph t) (inputs B I κ) := r.index.graph_mem r.laws r.k ht h

theorem asMaps (hd : Decoder G I κ D) : Maps G (inputs B I κ) (Cantor B) D := by
  intro t ht h
  have e := r.index.recover r.laws r.ext r.k ht h
  have m := r.laws.maps r.index.named r.k ht h
  obtain ⟨⟨y,hy,hm,he⟩,hu⟩ := hd _ (r.index.array _ ht) (fun _ hi => m.eval r.index ht hi)
  exact ⟨⟨_,hy,hm,edge_move he (Same.symm e) (same_refl _)⟩,fun a ha b hb p =>
    hu a ha b hb ⟨edge_move p.1 e (same_refl _),edge_move p.2 e (same_refl _)⟩⟩

theorem decoder (hd : Own M D) (h : In G D (decoders B I κ)) : Decoder G I κ D := by
  intro t ht h'
  exact r.laws.maps r.inputOwn r.c hd h _ (r.index.code t ht).1 (r.tuple_mem ht h')

theorem trim_mem (hd : Own M D) (h : Decoder G I κ D) :
    In G (trim I κ D) (decoders B I κ) := r.laws.restrict r.inputOwn r.c hd (r.asMaps h)

theorem input_mem (t : I → Trace M (Color κ)) : In G (graph (input B t)) (inputs B I κ) :=
  r.tuple_mem (r.sound.inputs t) fun i _ =>
    G.mono (checkedRoster_mem_at κ.ord (t i).val).ge G.top

theorem input_full [Fintype I] {t : Name B} (ht : Own M t) (h : In G t (inputs B I κ)) :
    ∃ u : I → Trace M (Color κ), Same G t (graph (input B u)) := by
  have m := r.laws.maps r.index.named r.k ht h
  have get (i : I) := (r.sound.labels.2 _ (r.index.read _ ht i (r.all i)).1).mp
    (m.eval r.index ht (r.all i))
  choose u hu using get
  refine ⟨u,Same.trans (r.index.recover r.laws r.ext r.k ht h) ?_⟩
  unfold Same
  rw [graph_eq]
  exact G.finite _ hu

theorem bank_mem (s : Indexing G I κ τ) (ho : Own M L)
    (hd : ∀ j : τ.ToType, Has M j → Decoder G I κ (Raw.read L (key j))) :
    In G (graph (clean I κ τ L)) (banks B I κ τ) := by
  apply s.access.graph_mem r.laws r.decoderOwn (s.norm _ ho)
  rintro ⟨j,⟨⟩⟩ hj
  exact r.trim_mem (s.access.read _ ho _ hj).1 (hd j (s.outKey _ hj))

theorem bank_read (s : Indexing G I κ τ) (ho : Own M L)
    (h : In G L (banks B I κ τ)) :
    Reads G (slots τ) L ∧
      ∀ j : τ.ToType, Has M j → Decoder G I κ (Raw.read L (key j)) := by
  have m := r.laws.maps s.access.named r.decoderOwn ho h
  exact ⟨m.reads s.access,fun j hj => r.decoder (s.access.read _ ho _ (s.inKey _ hj)).1
    (m.eval s.access ho (s.inKey _ hj))⟩

theorem bank_value (s : Indexing G I κ τ) (ho : Own M L)
    (h : In G L (banks B I κ τ)) {j : τ.ToType} (hj : Has M j)
    (u : I → Trace M (Color κ)) :
    ∃ D y : Name B, Own M D ∧ Own M y ∧ In G D (decoders B I κ) ∧ In G y (Cantor B) ∧
      In G (pair (keyName B (key j)) D) L ∧ In G (pair (graph (input B u)) y) D ∧
      evaluate G (Raw.read L (key j)) u = bits G y := by
  obtain ⟨hl,hd⟩ := r.bank_read s ho h
  obtain ⟨y,⟨hy,hc,he⟩,hv⟩ := total r.sound (hd _ hj) u
  obtain ⟨hD,hk⟩ := s.access.read _ ho _ (s.inKey _ hj)
  exact ⟨_,y,hD,hy,(r.laws.maps s.access.named r.decoderOwn ho h).eval s.access ho
    (s.inKey _ hj),hc,hk hl,he,hv⟩

end Frame

end IU1794.Extension.Internal
end
