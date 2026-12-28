import TreeDeciders
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension Cross StemCode
namespace Reading
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}
variable {π τ ρ₀ δ₀ γ₀ : V.obj}

def Hits (V : ZFCModel.{0}) (P L A : V.obj) (G : Set V.obj) :=
  ∀ D, V.mem D A → DenseOn V P L D → ∃ p ∈ G, V.mem p A ∧ V.mem p D

theorem observed (Z : Presentation O) (d : DigitTable Z V.omega τ U)
    (s : Schedule V Z.carrier Z.edges U f g S) (l : V.sub S A)
    (h : Generic O G) (t : Hits V Z.carrier Z.edges A G) (m : V.mem i V.omega) :
    (extension Z h).mem (check Z h i) (h.name τ) ↔
      ∃ p ∈ G, V.mem p A ∧ V.mem p (V.app f i) := by
  rw [digit_mem Z d h m]
  have w := to_meets Z h
  obtain ⟨e,r⟩ := s.2.2.2 _ m
  constructor
  · rintro ⟨p,a,z⟩
    obtain ⟨q,b,k,y⟩ := t _ (l _ (s.2.1.2 _ m).1) (dense (graph_order Z) r)
    refine ⟨q,b,k,((r _).mp y).2.resolve_right ?_⟩
    intro n
    obtain ⟨u,v,j,i⟩ := w.directed _ _ b a
    exact n _ (w.inside _ v) j ((e _).mpr ⟨w.inside _ v,p,w.inside _ a,z,i⟩)
  rintro ⟨p,a,_,z⟩
  obtain ⟨_,q,b,k,y⟩ := (e _).mp z
  exact ⟨q,w.weak _ _ a b y,k⟩

def Stream (V : ZFCModel.{0}) (b : V.obj) (G : Set V.obj) : Set V.obj :=
  {i | V.mem i V.omega ∧ V.app b i ∈ G}

def Accept (V : ZFCModel.{0}) (π d r : V.obj) (Y : Set V.obj) :=
  ∀ i, V.mem i d → ∃ n, n ∈ Y ∧ Bit V π r i n

def Scan (V : ZFCModel.{0}) (π r : V.obj) (Y : Set V.obj) (i : V.obj) :=
  ∃ n, n ∈ Y ∧ Bit V π r i n

structure Reader (Z : Presentation O) (A b π τ d r t : V.obj) : Prop where
  domain : V.Map b V.omega A
  full : V.Onto b V.omega A
  grid : Grid V π
  tags : V.mem d (C V)
  matrix : V.mem r (C V)
  tape : V.mem t (C V)
  test : ∀ G, Accept V π d r (Stream V b G) ↔ Hits V Z.carrier Z.edges A G
  digit : ∀ {G} (h : Generic O G), Accept V π d r (Stream V b G) →
    ∀ i, V.mem i V.omega →
      ((extension Z h).mem (check Z h i) (h.name τ) ↔ Scan V π t (Stream V b G) i)

theorem scan_matrix (m : V.Map b V.omega A) (o : V.Onto b V.omega A)
    (w : V.Map f V.omega X) (c : Cross.Matrix V π b f r) (i : V.obj) (h : V.mem i V.omega) :
    Scan V π r (Stream V b G) i ↔ ∃ p ∈ G, V.mem p A ∧ V.mem p (V.app f i) := by
  constructor
  · rintro ⟨n,⟨j,d⟩,a⟩
    exact ⟨_,d,(m.2 _ j).1,(matrix_at m w c h j).mp a⟩
  rintro ⟨p,g,u,v⟩
  obtain ⟨n,j,rfl⟩ := o _ u
  exact ⟨_,⟨j,g⟩,(matrix_at m w c h j).mpr v⟩
end Reading

end IU13B2.Dyadic.InternalTree
