import InternalBanks1794

/-! The actual tagged projections share one function of the face.
The full graph-set minimum is transported in both directions. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

variable [Nontrivial I] {X : I → Type u} {τ : Ordinal.{u}} {L A F : Name B}
abbrev sites (X : I → Type u) := (faceSystem X).Entry
def tables (B : Type u) [CompleteBooleanAlgebra B] (X : I → Type u) :=
  space (keys B (sites X)) (Cantor B)
def labels (B : Type u) [CompleteBooleanAlgebra B] (X : I → Type u) (κ : Cardinal.{u}) :=
  space (keys B (TaggedFace X)) (ord B κ)
def faceInput (X : I → Type u) (F : Name B) (x : Tuple X) :=
  fun i => Raw.read F (tag X x i)
def ReadsAt (X : I → Type u) (G : Generic M B) (L A F : Name B) (j : τ.ToType) :=
  ∀ x : Tuple X, Has M x → Decodes G (Raw.read L (key j))
    (faceInput X F x) (Raw.read A (coord X x))
def CompleteBank (X : I → Type u) (G : Generic M B) (κ : Cardinal.{u})
    (τ : Ordinal.{u}) (L : Name B) :=
  ∀ A : Name B, Own M A → In G A (tables B X) → ∃ j : τ.ToType, Has M j ∧
    ∃ F : Name B, Own M F ∧ In G F (labels B X κ) ∧ ReadsAt X G L A F j
def Covered (X : I → Type u) (G : Generic M B) (κ : Cardinal.{u}) (τ : Ordinal.{u}) :=
  ∃ L : Name B, Own M L ∧ In G L (banks B I κ τ) ∧ CompleteBank X G κ τ L

structure Domains (G : Generic M B) (κ : Cardinal.{u}) (X : I → Type u) : Prop where
  frame : Frame G I κ
  axes : ∀ i : I, Access G (X i)
  site : Access G (sites X)
  face : Access G (TaggedFace X)
  point : ∀ x : Tuple X, Has M x → Has M (coord X x)
  fromPoint : ∀ z : sites X, Has M z → Has M z.2
  tagKey : ∀ x : Tuple X, Has M x → ∀ i, Has M (tag X x i)
  tuple : ∀ F : Name B, Own M F → ∀ x : Tuple X, Has M x → Own M (faceInput X F x)
  closed : Closed X M B

theorem domains [Fintype I] (κ : Cardinal.{u}) (X : I → Type u) :
    ∀ᶠ M in club, ∀ G : Generic M B, Domains G κ X := by
  have ax := each (fun M i => ∀ G : Generic M B, Access G (X i)) (fun i => access _)
  have tagH := diagonalS fun x : Tuple X =>
    each (fun M i => Has M (tag X x i)) (fun i => has (tag X x i))
  filter_upwards [frame (I := I) (B := B) κ,ax,access (B := B) (sites X),
    access (B := B) (TaggedFace X),diagonalS (fun x => has (coord X x)),
    diagonalS (fun z : sites X => has z.2),tagH,
    diagonal (fun F : Name B => diagonalS fun x => own (faceInput X F x)),
    closed (B := B) X] with M h k s f a b t u c G
  exact ⟨h G,fun i => k i G,s G,f G,a,b,t,u,c⟩

namespace Domains
variable (d : Domains G κ X)
include d

theorem tableOwn : Own M (tables B X) := (d.frame.laws.funs _ d.site.named _ d.frame.c).1
theorem labelOwn : Own M (labels B X κ) := (d.frame.laws.funs _ d.face.named _ d.frame.k).1

theorem tableMaps (ho : Own M A) :
    RealTable X G A ↔ Maps G (keys B (sites X)) (Cantor B) A := by
  constructor
  · intro h
    apply d.site.maps ho h.1
    rintro ⟨⟨⟩,x⟩ hx
    exact h.2 x (d.fromPoint _ hx)
  · exact fun h => ⟨h.reads d.site,fun x hx => h.eval d.site ho (d.point x hx)⟩

theorem labelMaps (ho : Own M F) :
    Labeling X G κ F ↔ Maps G (keys B (TaggedFace X)) (ord B κ) F :=
  ⟨fun h => d.face.maps ho h.1 h.2,fun h =>
    ⟨h.reads d.face,fun _ ha => h.eval d.face ho ha⟩⟩

theorem tuple_mem (ho : Own M F) (hf : Labeling X G κ F)
    {x : Tuple X} (hx : Has M x) : In G (graph (faceInput X F x)) (inputs B I κ) :=
  d.frame.tuple_mem (d.tuple _ ho _ hx) (fun i _ => hf.2 _ (d.tagKey x hx i))

theorem cover_forward [Fintype I] (s : Indexing G I κ τ) (h : Universal X G κ τ) :
    Covered X G κ τ := by
  obtain ⟨L,ho,⟨_,hd⟩,hcov⟩ := h
  have hc := s.norm L ho
  let g := clean I κ τ L
  refine ⟨graph g,(s.access.code _ hc).1,d.frame.bank_mem s ho hd,fun A ha hA => ?_⟩
  have ht := (d.tableMaps ha).mpr (d.frame.laws.maps d.site.named d.frame.c ha hA)
  obtain ⟨j,hj,F,hf,hl,he⟩ := hcov A ha ht
  let F' := restrictGraph (keys B (TaggedFace X)) (ord B κ) F
  have m := (d.labelMaps hf).mp hl
  have ownF := ((d.frame.laws.funs _ d.face.named _ d.frame.k).2 _ hf).1
  have typed := d.frame.laws.restrict d.face.named d.frame.k hf m
  have label := (d.labelMaps ownF).mpr (d.frame.laws.maps d.face.named d.frame.k ownF typed)
  refine ⟨j,hj,F',ownF,typed,fun x hx => ?_⟩
  have hg : Decodes G (Raw.read L (key j)) (faceInput X F' x) (Raw.read A (coord X x)) :=
    move_decodes (he x hx) (fun i => Same.symm (d.face.clean_read d.frame.laws d.frame.k
      hf m (d.tagKey x hx i))) (same_refl _)
  have hh : Decodes G (g (key j)) (faceInput X F' x) (Raw.read A (coord X x)) :=
    restricted.mpr ⟨pair_product.mpr ⟨d.tuple_mem ownF label hx,ht.2 x hx⟩,hg⟩
  exact In.move hh (same_refl _) (Same.symm (read_eq G g _))

theorem cover_reverse [Fintype I] (s : Indexing G I κ τ) (h : Covered X G κ τ) :
    Universal X G κ τ := by
  obtain ⟨L,ho,hl,hcov⟩ := h
  refine ⟨L,ho,d.frame.bank_read s ho hl,fun A ha hA => ?_⟩
  have m := (d.tableMaps ha).mp hA
  have ownA := ((d.frame.laws.funs _ d.site.named _ d.frame.c).2 _ ha).1
  obtain ⟨j,hj,F,hf,hF,he⟩ := hcov _ ownA (d.frame.laws.restrict d.site.named d.frame.c ha m)
  refine ⟨j,hj,F,hf,(d.labelMaps hf).mpr (d.frame.laws.maps d.face.named d.frame.k hf hF),
    fun x hx => ?_⟩
  exact move_decodes (he x hx) (fun _ => same_refl _)
    (d.site.clean_read d.frame.laws d.frame.c ha m (d.point _ hx))

theorem cover_iff [Fintype I] (s : Indexing G I κ τ) :
    Covered X G κ τ ↔ Universal X G κ τ := ⟨d.cover_reverse s,d.cover_forward s⟩

theorem ordinary [Fintype I] (s : Indexing G I κ τ) :
    Covered X G κ τ ↔ OrdinaryUniversal X G κ τ :=
  (d.cover_iff s).trans (ordinary_iff X d.closed d.frame.sound τ).symm

end Domains

end IU1794.Extension.Internal
end
