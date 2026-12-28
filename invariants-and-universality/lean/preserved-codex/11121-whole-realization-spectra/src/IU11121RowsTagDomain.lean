import IU11121RowsTagEvaluation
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

theorem signalBoxD (V : ZFCModel.{0}) (K A X : Nat) :
    V.D (fun z => SignalBox V (z K) (z A) (z X)) := by
  unfold SignalBox FiniteSet
  repeat' first | apply D.orderedEq | apply D.product | apply D.equi | apply D.iff | apply D.atom | apply D.sub |
    apply D.some | apply D.both | apply D.every | apply liftatom | apply tIndex | apply tOmega

theorem SignalBox.same (a : SignalBox V K A X) (b : SignalBox V K A Y) : X = Y := by
  obtain ⟨B,L,Z,p,t,r,s⟩ := a
  obtain ⟨B',L',Z',p',t',r',s'⟩ := b
  obtain rfl := V.laws.ext _ _ (fun z => (p z).trans (p' z).symm)
  obtain rfl := V.laws.ext _ _ (fun z => (t z).trans (t' z).symm)
  obtain rfl := V.laws.ext _ _ (fun z => (r z).trans (r' z).symm)
  exact V.laws.ext _ _ (fun z => (s z).trans (s' z).symm)

def IndexedTag (V : ZFCModel.{0}) (φ : Formula) (J C E c B A K z : V.obj) :=
  ∃ X T, SignalBox V K A X ∧ V.sub T X ∧ V.AtMost T V.omega ∧
    ValidTagName V φ J C E c B T z ∧ ∀ t, V.mem t z → ∃ a p, t = V.ordered a p

theorem indexedTagD (V : ZFCModel.{0}) (φ : Formula) (J C E c B A K z : Nat) :
    V.D (fun s => IndexedTag V φ (s J) (s C) (s E) (s c) (s B) (s A) (s K) (s z)) := by
  unfold IndexedTag
  repeat' first | apply signalBoxD | apply tagNameD | apply liftatMost | apply D.sub |
    apply D.atom | apply D.orderedEq | apply D.both | apply D.imp | apply D.every | apply D.some |
    apply tIndex | apply tOmega

theorem clean_tag (V : ZFCModel.{0}) (φ : Formula) (J C E c B T : V.obj) :
    ∃ z, ValidTagName V φ J C E c B T z ∧ ∀ t, V.mem t z → ∃ a p, t = V.ordered a p := by
  obtain ⟨u,h⟩ := tag_name V φ J C E c B T
  obtain ⟨z,k⟩ := V.cut u (V.env B) (fun s => ∃ a p, s 0 = V.ordered a p) (by sets16410)
  exact ⟨z,fun a p => (k _).trans ((and_iff_left ⟨a,p,rfl⟩).trans (h a p)),
    fun _ m => ((k _).mp m).2⟩

theorem IndexedTag.domain (h : IndexedTag V φ J C E c B A K z)
    (pr : V.Product (V.sUnion (V.sUnion B)) c Y) : V.mem z (V.power Y) := by
  obtain ⟨_,_,_,_,_,tag,pairs⟩ := h
  apply (V.laws.power_spec _ _).mpr
  intro t mt
  obtain ⟨u,p,rfl⟩ := pairs _ mt
  obtain ⟨mp,_,_,_,_,_,_,_,_,au,_⟩ := (tag _ _).mp mt
  exact (product_entry pr _ _).mpr ⟨second_bound au,mp⟩

end
end IU11121.Spectra.FreshRows
