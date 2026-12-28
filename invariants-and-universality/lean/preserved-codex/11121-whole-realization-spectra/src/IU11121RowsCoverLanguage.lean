import IU11121RowsCoverIndex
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

open IU11122 (obs_congr obs_const obs_and obs_or obs_not obs_all obs_some obs_imp)

variable {P₀ Q₁ : V.obj → Prop} {Q₂ Q₃ : V.obj → V.obj → Prop}
variable {p₃ q₃ : Prop} {r₃ : V.obj → Prop}
variable {pt : WindowPoint V W ι J H H₁}

variable {G₃ D₃ : W.obj}

variable {Z' b' c' g' μ' O₁ : W.obj}

def FieldRule (V : ZFCModel.{0}) (h μ q : V.obj) (test : V.obj → Prop) :=
  (∀ i, V.mem i V.omega → test i → ¬V.mem q (V.app μ (V.app h i))) ∧
    (∀ i j k, V.mem i V.omega → V.mem j V.omega → V.mem k V.omega →
      UnionOf V.toSets (V.app h i) (V.app h j) (V.app h k) → test i → test j → test k)

def RosterCover (V : ZFCModel.{0}) (X H h μ q t : V.obj) :=
  FieldRule V h μ q (fun n => V.mem n t) ∧
    ∀ x, V.mem x X → V.mem x H → ∃ i, V.mem i V.omega ∧ V.mem i t ∧ V.mem x (V.app h i)

theorem BaseChange.union (bc : BaseChange V W ι) :
    UnionOf W.toSets (ι a) (ι b) (ι c) ↔ UnionOf V.toSets a b c := by
  constructor
  · intro h z
    exact (bc.mem _ _).symm.trans ((h _).trans (or_congr (bc.mem _ _) (bc.mem _ _)))
  intro h z
  rw [bc.members,bc.members,bc.members]
  constructor
  · rintro ⟨x,m,rfl⟩
    exact ((h _).mp m).imp (fun k => ⟨_,k,rfl⟩) (fun k => ⟨_,k,rfl⟩)
  rintro (⟨x,m,rfl⟩|⟨x,m,rfl⟩)
  · exact ⟨x,(h _).mpr (.inl m),rfl⟩
  exact ⟨x,(h _).mpr (.inr m),rfl⟩

theorem BaseChange.roster (bc : BaseChange V W ι) (std : StandardApp V) (st : StandardApp W) :
    RosterCover W (ι X) (ι H) (ι h) (ι μ) (ι q) T₁ ↔
      FieldRule V h μ q (fun n => W.mem (ι n) T₁) ∧
        ∀ x, V.mem x X → V.mem x H → ∃ i, V.mem i V.omega ∧ W.mem (ι i) T₁ ∧ V.mem x (V.app h i) := by
  have rule : FieldRule W (ι h) (ι μ) (ι q) (fun n => W.mem n T₁) ↔
      FieldRule V h μ q (fun n => W.mem (ι n) T₁) := by
    constructor
    · rintro ⟨a,b⟩
      constructor
      · intro i mi hit
        have e := a _ ((bc.nat _).mpr mi) hit
        rwa [bc.standard std st,bc.standard std st,bc.mem] at e
      intro i j k mi mj mk join
      apply b _ _ _ ((bc.nat _).mpr mi) ((bc.nat _).mpr mj) ((bc.nat _).mpr mk)
      rw [bc.standard std st,bc.standard std st,bc.standard std st]
      exact bc.union.mpr join
    rintro ⟨a,b⟩
    constructor
    · intro i m hit
      obtain ⟨i,mi,rfl⟩ := bc.naturals m
      rw [bc.standard std st,bc.standard std st,bc.mem]
      exact a _ mi hit
    intro i j k u v w join
    obtain ⟨i,mi,rfl⟩ := bc.naturals u
    obtain ⟨j,mj,rfl⟩ := bc.naturals v
    obtain ⟨k,mk,rfl⟩ := bc.naturals w
    rw [bc.standard std st,bc.standard std st,bc.standard std st] at join
    exact b _ _ _ mi mj mk (bc.union.mp join)
  refine and_congr rule ?_
  constructor
  · intro a x mx hx
    obtain ⟨i,m,e,k⟩ := a _ ((bc.mem _ _).mpr mx) ((bc.mem _ _).mpr hx)
    obtain ⟨i,mi,rfl⟩ := bc.naturals m
    rw [bc.standard std st,bc.mem] at k
    exact ⟨i,mi,e,k⟩
  intro a x m k
  obtain ⟨x,mx,rfl⟩ := (bc.members _ _).mp m
  obtain ⟨i,mi,e,l⟩ := a _ mx ((bc.mem _ _).mp k)
  refine ⟨_,(bc.nat _).mpr mi,e,?_⟩
  rw [bc.standard std st,bc.mem]
  exact l

end
end IU11121.Spectra.FreshRows
