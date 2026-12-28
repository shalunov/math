import IU11121RowsTagDomain
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

def TagCatalogue (V : ZFCModel.{0}) (φ : Formula) (J C E c B A K L : V.obj) :=
  ∀ z, V.mem z L ↔ IndexedTag V φ J C E c B A K z

theorem catalogueD (V : ZFCModel.{0}) (φ : Formula) (J C E c B A K L : Nat) :
    V.D (fun s => TagCatalogue V φ (s J) (s C) (s E) (s c) (s B) (s A) (s K) (s L)) := by
  unfold TagCatalogue
  repeat' first | apply indexedTagD | apply D.iff | apply D.atom | apply D.every

theorem catalogue (V : ZFCModel.{0}) (φ : Formula) (J C E c B A K : V.obj) :
    ∃ L, TagCatalogue V φ J C E c B A K L := by
  obtain ⟨Y,pr⟩ := V.cartesian (V.sUnion (V.sUnion B)) c
  obtain ⟨L,h⟩ := V.cut (V.power Y)
    (push J (push C (push E (push c (push B (push A (V.env K)))))))
    (fun s => IndexedTag V φ (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0))
    (by apply indexedTagD)
  exact ⟨L,fun z => ⟨fun m => ((h _).mp m).2,fun m => (h _).mpr ⟨m.domain pr,m⟩⟩⟩

theorem TagCatalogue.small (h : TagCatalogue V φ J C E c B A K L)
    (gch : V.GCH) (mk : V.mem K V.omegaTwo) (alph : V.AtMost A V.omega) :
    V.AtMost L V.omegaOne := by
  obtain ⟨Y,sm,X,box,all⟩ := trace_alphabet gch mk alph
  obtain ⟨r,rd⟩ := V.relate L Y (push J (push C (push E (push c (V.env B)))))
    (fun s => ValidTagName V φ (s 2) (s 3) (s 4) (s 5) (s 6) (s 1) (s 0))
    (by apply tagNameD)
  change V.Rel L Y r (fun z T => ValidTagName V φ J C E c B T z) at rd
  refine ZFCModel.trans (disjoint_codes rd ?_ ?_) sm
  · intro z m
    obtain ⟨W,T,b,sub,k,v,_⟩ := (h _).mp m
    obtain rfl := b.same box
    exact ⟨T,(all _).mpr ⟨sub,k⟩,v⟩
  intro z w T mz mw _ p q
  obtain ⟨_,_,_,_,_,_,ez⟩ := (h _).mp mz
  obtain ⟨_,_,_,_,_,_,ew⟩ := (h _).mp mw
  apply V.laws.ext
  intro t
  constructor
  · intro m
    obtain ⟨a,b,rfl⟩ := ez t m
    exact (q _ _).mpr ((p _ _).mp m)
  intro m
  obtain ⟨a,b,rfl⟩ := ew t m
  exact (p _ _).mpr ((q _ _).mp m)

end
end IU11121.Spectra.FreshRows
