import IU11121RowsLaterPlan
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

def FilterLabel (V : ZFCModel.{0}) (C H : V.obj) :=
  (∀ p, V.mem p C → ∃ u, V.atPair H u p ∧ Checked V C p u) ∧
    ∀ u p, V.atPair H u p → Checked V C p u

theorem filterLabelD (V : ZFCModel.{0}) (C H : ℕ) :
    V.D (fun z => FilterLabel V (z C) (z H)) := by
  unfold FilterLabel
  repeat' first | apply dChecked | apply D.atPair | apply D.atom | apply D.imp |
    apply D.every | apply D.some | apply D.both

theorem filter_label (V : ZFCModel.{0}) (C : V.obj) : ∃ H, FilterLabel V C H := by
  obtain ⟨T,h,tot⟩ := family (x := C) (fun y _ => labels_total V C y)
  obtain ⟨U,u⟩ := V.relate (V.sUnion (V.sUnion T)) C (V.env T)
    (fun s => V.atPair (s 2) (s 1) (s 0)) (D.atPair V 5 1 0)
  refine ⟨U,?_,?_⟩
  · intro p mp
    obtain ⟨a,m⟩ := tot _ mp
    exact ⟨a,(u.2 _ _ (second_bound m) mp).mpr m,T,h,m⟩
  intro a p m
  obtain ⟨x,y,hx,hy,e⟩ := u.1 _ m
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
  exact ⟨T,h,(u.2 _ _ hx hy).mp m⟩

theorem FilterLabel.read (P : Presentation O) (g : Generic O G₀)
    (lab : FilterLabel V P.carrier H) :
    ContainsFilter V (extension P g) (check P g) G₀ (g.name H) := by
  intro z
  refine (g.members _ _).trans ?_
  constructor
  · rintro ⟨v,p,hp,m,rfl⟩
    exact ⟨p,hp,check_eq P g (lab.2 _ _ m)⟩
  rintro ⟨p,hp,rfl⟩
  obtain ⟨v,m,c⟩ := lab.1 p ((P.valid _).mpr (g.valid _ hp))
  exact ⟨v,p,hp,m,(check_eq P g c).symm⟩

theorem ContainsFilter.unique {K₁ : W.obj} (a : ContainsFilter V W ι G₀ H₁)
    (b : ContainsFilter V W ι G₀ K₁) : H₁ = K₁ :=
  W.laws.ext _ _ fun _ => (a _).trans (b _).symm

end
end IU11121.Spectra.FreshRows
