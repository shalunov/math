import IU11121RowsConcurrentRequirements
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

def LayerRead (d : MeasuredIteration V Z J) (book : ScaleBook d) (A F H p i : V.obj) :=
  ∃ S L Y u, V.sub S F ∧ V.sub S i ∧ Patterns V A S H L Y ∧
    Forcing.Prefix V.toSets p i u ∧ PatternPrefix d book i u L Y

def PrefixQuery (V : ZFCModel.{0}) (θ : Formula) (J C E e i u L Y : V.obj) :=
  ∀ v, V.atPair e v u → ∃ a f w b, V.atPair e a v ∧ V.mem f L ∧ V.atPair Y f w ∧
    ShowCode V θ J C E a f ∧ Forcing.Prefix V.toSets w i b ∧ V.atPair e a b

def LayerQuery (V : ZFCModel.{0}) (θ : Formula) (J C E A F H p i : V.obj) :=
  ∃ S L Y u e, V.sub S F ∧ V.sub S i ∧ Patterns V A S H L Y ∧
    Forcing.Prefix V.toSets p i u ∧ V.atPair E i e ∧ PrefixQuery V θ J C E e i u L Y

theorem layerD (V : ZFCModel.{0}) (θ : Formula) (J C E A F H p i : Nat) :
    V.D (fun z => LayerQuery V θ (z J) (z C) (z E) (z A) (z F) (z H) (z p) (z i)) := by
  unfold LayerQuery PrefixQuery
  repeat' first | apply showD | apply patternsD | apply prefixD | apply D.sub | apply D.atPair |
    apply D.atom | apply D.some | apply D.both | apply D.every | apply D.imp

theorem prefix_query [Countable V.obj] (book : ScaleBook D₀) (code : AboveFormula φ)
    (mi : V.mem i J) :
    PrefixQuery V φ J book.conditions book.edges (book.table.code i mi).edges i u L Y ↔
      PatternPrefix D₀ book i u L Y := by
  unfold PrefixQuery PatternPrefix
  simp only [(book.table.code i mi).edge]
  refine forall_congr' fun _ => forall_congr' fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => and_congr_right fun l => ?_
  rw [shows_iff book code (initial_inclusion D₀ mi l.1).1]

theorem layer_query [Countable V.obj] (book : ScaleBook D₀) (code : AboveFormula φ)
    (mi : V.mem i J) :
    LayerQuery V φ J book.conditions book.edges A F H p i ↔ LayerRead D₀ book A F H p i := by
  constructor
  · rintro ⟨S,L,Y,u,e,a,b,c,q,h,r⟩
    obtain rfl := (book.table.edges _ mi _).mp h
    exact ⟨S,L,Y,u,a,b,c,q,(prefix_query book code mi).mp r⟩
  rintro ⟨S,L,Y,u,a,b,c,q,r⟩
  exact ⟨S,L,Y,u,_,a,b,c,q,(book.table.edges _ mi _).mpr rfl,(prefix_query book code mi).mpr r⟩

end
end IU11121.Spectra.FreshRows
