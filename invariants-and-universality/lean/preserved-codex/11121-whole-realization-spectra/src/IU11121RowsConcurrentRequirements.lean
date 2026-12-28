import IU11121RowsFinitePatterns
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

theorem BranchTable.below (h : BranchTable P κ A D v x y q T) (le : Forcing.Refines O u v) :
    BranchTable P κ A D u x y q T := by
  obtain ⟨k,X,F,m,s,t,a,b,l⟩ := h
  exact ⟨k,X,F,m,s,t,a,b,fun _ g gu => l _ g (g.weaker _ gu _ le)⟩

theorem joint_requirement (P : Presentation O) (h : DenseBelow O p H) (r : DenseBelow O p X) :
    ∃ B, DenseBelow O p B ∧ V.sub B H ∧
      ∀ w, V.mem w B → ∃ v, V.mem v X ∧ Forcing.Refines O w v := by
  obtain ⟨B,b⟩ := V.cut H (push X (V.env P.edges))
    (fun z => ∃ v, V.mem v (z 1) ∧ V.atPair (z 2) (z 0) v) (by sets16410)
  have sub : V.sub B H := fun _ m => ((b _).mp m).1
  refine ⟨B,⟨fun _ m => h.1 _ (sub _ m),?_⟩,sub,?_⟩
  · intro q qp
    obtain ⟨v,mv,vq⟩ := r.2 q qp
    obtain ⟨w,mw,wv⟩ := h.2 _ (vq.trans qp)
    exact ⟨w,(b _).mpr ⟨mw,v,mv,(P.edge _ _).mpr wv⟩,wv.trans vq⟩
  intro w mw
  obtain ⟨v,mv,t⟩ := ((b _).mp mw).2
  exact ⟨_,mv,(P.edge _ _).mp t⟩

theorem joint_tables (d : MeasuredIteration V Z J)
    (mi : V.mem i J) (P : Presentation (d.stages i).forcing)
    (h : DenseBelow d.order p H) (dx : DenseBelow d.order p X)
    (tables : ∀ w, V.mem w X → ∀ v, Forcing.Prefix V.toSets w i v →
      BranchTable P κ A D v x y q T) :
    ∃ B, DenseBelow d.order p B ∧ V.sub B H ∧
      ∀ w, V.mem w B → ∀ v, Forcing.Prefix V.toSets w i v →
        BranchTable P κ A D v x y q T := by
  obtain ⟨B,db,sb,ev⟩ := joint_requirement d.presentation h dx
  refine ⟨B,db,sb,?_⟩
  intro w mw v pv
  obtain ⟨t,mt,wt⟩ := ev _ mw
  obtain ⟨u,pu⟩ := prefix_exists V t i
  exact (tables _ mt _ pu).below (wt.2.2.2 _ mi _ _ pv pu).1

end
end IU11121.Spectra.FreshRows
