import IU11121RowsExtendPattern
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

def BranchFamily (V : ZFCModel.{0}) (A D L U : V.obj) :=
  (∃ T, V.Map U L T) ∧ ∀ f, V.mem f L → ∃ X, V.sub X A ∧ FiniteSet V X ∧
    V.Map (V.app U f) X D ∧ SeparatedStems V X

theorem BranchFamily.bound (fam : BranchFamily V A D L U) (fin : FiniteSet V L) :
    ∃ B, FiniteSet V B ∧ ∀ f, V.mem f L → ∀ x w, V.atPair (V.app U f) x w → V.mem x B := by
  obtain ⟨_,m⟩ := fam.1
  obtain ⟨R,rr⟩ := V.relate L (V.power A) (V.env U)
    (fun z => ∃ t, V.atPair (z 2) (z 0) t ∧ ∀ x w, V.atPair t x w → V.mem x (z 1))
    (by sets16410)
  obtain ⟨B,sub,fb,all⟩ := collect_finite (R:=R) (D:=A) fin (by
    intro f mf
    obtain ⟨X,s,h,r,_⟩ := fam.2 _ mf
    exact ⟨X,s,h,(rr.2 _ _ mf ((V.laws.power_spec _ _).mpr s)).mpr
      ⟨_,(m.2 _ mf).2,fun _ _ k => (pair_domain r k).1⟩⟩)
  refine ⟨B,fb,?_⟩
  intro f mf x w k
  obtain ⟨b,t,h⟩ := all _ mf
  obtain ⟨v,y,z⟩ := (rr.2 _ _ mf ((V.laws.power_spec _ _).mpr (join_sub (V:=V) t sub))).mp h
  obtain rfl := map_at m y
  exact t _ (z _ _ k)

def ExpandedBy (V : ZFCModel.{0}) (L U i g w : V.obj) :=
  ∃ f x t, V.mem f L ∧ V.atPair U f t ∧ V.atPair t x w ∧ ExtendsAt V g f i x

theorem expandedD (V : ZFCModel.{0}) (L U i g w : Nat) :
    V.D (fun z => ExpandedBy V (z L) (z U) (z i) (z g) (z w)) := by
  unfold ExpandedBy ExtendsAt
  sets16410

theorem ExpandedBy.unpack (fam : BranchFamily V A D L U) (h : ExpandedBy V L U i g w) :
    ∃ f x, V.mem f L ∧ V.atPair (V.app U f) x w ∧ ExtendsAt V g f i x := by
  obtain ⟨_,m⟩ := fam.1
  obtain ⟨f,x,t,mf,k,l,ext⟩ := h
  obtain rfl := map_at m k
  exact ⟨f,x,mf,l,ext⟩

end
end IU11121.Spectra.FreshRows
